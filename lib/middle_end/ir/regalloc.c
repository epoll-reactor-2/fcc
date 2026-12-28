/* regalloc.c - Register allocator.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/regalloc.h"
#include "middle_end/ir/ir.h"
#include "util/alloc.h"
#include "util/unreachable.h"
#include "util/vector.h"
#include <assert.h>
#include <stdint.h>
#include <string.h>

/* Theoretically possible number of instructions in a function. */
#define REG_ALLOC_INSTRS_LIMIT 8192

/**********************************************
 **            Per function state            **
 **********************************************/

struct reg_alloc_entry {
    struct ir_fn_decl   *fn;
    struct ir_reg_alloc *info;
};

typedef vector_t(struct reg_alloc_entry) reg_alloc_entry_vector_t;

static reg_alloc_entry_vector_t reg_alloc_map;

static struct ir_reg_alloc *reg_alloc_info_of(struct ir_fn_decl *fn, bool create)
{
    vector_foreach(reg_alloc_map, i) {
        if (vector_at(reg_alloc_map, i).fn == fn) {
            return vector_at(reg_alloc_map, i).info;
        }
    }

    if (!create) {
        return NULL;
    }

    struct reg_alloc_entry e = {
        .fn   = fn,
        .info = weak_calloc(1, sizeof (struct ir_reg_alloc))
    };
    vector_push_back(reg_alloc_map, e);

    return e.info;
}

void ir_reg_alloc_reset()
{
    vector_foreach(reg_alloc_map, i)
        weak_free(vector_at(reg_alloc_map, i).info);

    vector_free(reg_alloc_map);
}

const struct ir_reg_alloc *ir_reg_alloc_info(struct ir_fn_decl *fn)
{
    return reg_alloc_info_of(fn, /*create=*/0);
}

/**********************************************
 **         Program points and loops         **
 **********************************************/

/* The IR list order is the execution order, while `instr_idx` is
   just a label (passes are free to reorder the list). Live
   intervals are therefore expressed in list positions. */
struct reg_alloc_layout {
    struct ir_node *nodes[REG_ALLOC_INSTRS_LIMIT];
    /* instr_idx -> list position, -1 when unreachable. */
    int             pos_of[REG_ALLOC_INSTRS_LIMIT];
    uint64_t        count;
};

static void layout_build(struct reg_alloc_layout *l, struct ir_fn_decl *fn)
{
    memset(l->pos_of, 0xFF, sizeof (l->pos_of));
    l->count = 0;

    for (struct ir_node *it = fn->body; it; it = it->next) {
        if (l->count >= REG_ALLOC_INSTRS_LIMIT) {
            weak_fatal_error("Too many instructions in `%s`", fn->name);
        }
        l->nodes[l->count] = it;

        if (it->instr_idx < REG_ALLOC_INSTRS_LIMIT) {
            l->pos_of[it->instr_idx] = (int) l->count;
        }

        ++l->count;
    }
}

static int layout_target_pos(struct reg_alloc_layout *l, struct ir_node *stmt)
{
    uint64_t idx = 0;

    switch (stmt->type) {
    case IR_JUMP: idx = ((struct ir_jump *) stmt->ir)->idx;        break;
    case IR_COND: idx = ((struct ir_cond *) stmt->ir)->goto_label; break;
    default:
        return -1;
    }

    if (idx >= REG_ALLOC_INSTRS_LIMIT) {
        return -1;
    }

    return l->pos_of[idx];
}

/**********************************************
 **            Variable gathering            **
 **********************************************/

static enum ir_reg_class class_of_type(enum data_type dt, uint64_t ptr_depth)
{
    if (ptr_depth > 0) {
        return IR_REG_CLASS_INT;
    }

    return data_type_is_float(dt) ? IR_REG_CLASS_FLOAT : IR_REG_CLASS_INT;
}

/* A register may hold a variable only if assigning to it needs no
   extra narrowing: 4 byte integers are sign extended by the code
   generator, anything narrower would need a mask on every
   assignment and is cheaper to keep in memory. */
static bool width_fits_register(enum data_type dt, uint64_t ptr_depth, uint64_t bytes)
{
    if (ptr_depth > 0) {
        return 1;
    }

    switch (dt) {
    case D_T_INT:
    case D_T_FLOAT:
        return bytes == 4;
    case D_T_DOUBLE:
        return bytes == 8;
    default:
        return 0;
    }
}

static void var_declare(
    struct ir_reg_alloc *info,
    uint64_t             idx,
    enum data_type       dt,
    uint64_t             ptr_depth,
    bool                 memory_only
) {
    struct ir_reg_var *v = NULL;

    if (idx >= IR_REG_MAX_VARS) {
        weak_fatal_error("Too many variables (t%lu)", idx);
    }

    v = &info->vars[idx];

    v->used  = 1;
    v->class = class_of_type(dt, ptr_depth);
    v->bytes = ptr_depth > 0 ? 8 : ir_type_size(dt);
    v->reg   = -1;

    if (memory_only || !width_fits_register(dt, ptr_depth, v->bytes)) {
        v->memory_only = 1;
    }

    if (idx + 1 > info->vars_count) {
        info->vars_count = idx + 1;
    }
}

static void collect_vars(struct ir_reg_alloc *info, struct ir_fn_decl *fn)
{
    for (struct ir_node *it = fn->args; it; it = it->next) {
        if (it->type != IR_ALLOCA) {
            continue;
        }

        struct ir_alloca *a = it->ir;
        var_declare(info, a->idx, a->dt, a->ptr_depth, /*memory_only=*/0);
    }

    for (struct ir_node *it = fn->body; it; it = it->next) {
        switch (it->type) {
        case IR_ALLOCA: {
            struct ir_alloca *a = it->ir;
            var_declare(info, a->idx, a->dt, a->ptr_depth, /*memory_only=*/0);
            break;
        }
        case IR_ALLOCA_ARRAY: {
            struct ir_alloca_array *a = it->ir;
            /* Arrays are addressed through their base, never kept
               in a register. */
            var_declare(info, a->idx, a->dt, /*ptr_depth=*/1, /*memory_only=*/1);
            break;
        }
        default:
            break;
        }
    }
}

/**********************************************
 **             Symbol traversal             **
 **********************************************/

typedef void (*sym_visitor_t)(void *user, struct ir_node *sym, bool is_def);

static void visit_sym(sym_visitor_t cb, void *user, struct ir_node *ir, bool is_def)
{
    if (ir && ir->type == IR_SYM) {
        cb(user, ir, is_def);
    }
}

static void visit_operands(sym_visitor_t cb, void *user, struct ir_node *ir)
{
    if (!ir) {
        return;
    }

    switch (ir->type) {
    case IR_SYM:
        cb(user, ir, /*is_def=*/0);
        break;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        visit_sym(cb, user, bin->lhs, 0);
        visit_sym(cb, user, bin->rhs, 0);
        break;
    }
    case IR_FN_CALL: {
        struct ir_fn_call *call = ir->ir;
        for (struct ir_node *arg = call->args; arg; arg = arg->next) {
            visit_sym(cb, user, arg, 0);
        }
        break;
    }
    default:
        break;
    }
}

/* Reports every symbol referenced by a statement. A store to a
   plain symbol is the only definition the IR has; a store through
   a dereferenced symbol reads the pointer and writes memory. */
static void visit_stmt_syms(sym_visitor_t cb, void *user, struct ir_node *stmt)
{
    switch (stmt->type) {
    case IR_STORE: {
        struct ir_store *store = stmt->ir;
        struct ir_sym   *to    = store->idx->type == IR_SYM ? store->idx->ir : NULL;

        visit_sym(cb, user, store->idx, to && !to->deref);
        visit_operands(cb, user, store->body);
        break;
    }
    case IR_BIN:
    case IR_FN_CALL:
        visit_operands(cb, user, stmt);
        break;
    case IR_COND:
        visit_operands(cb, user, ((struct ir_cond *) stmt->ir)->cond);
        break;
    case IR_RET: {
        struct ir_ret *ret = stmt->ir;
        if (ret->body) {
            visit_operands(cb, user, ret->body);
        }
        break;
    }
    default:
        break;
    }
}

/**********************************************
 **            Live interval pass            **
 **********************************************/

static uint64_t refs[IR_REG_MAX_VARS];
static bool     local[IR_REG_MAX_VARS];

struct liveness_ctx {
    struct ir_reg_alloc *info;
    int                  pos;
    uint64_t             weight;
};

static void liveness_visitor(void *user, struct ir_node *sym_node, bool unused is_def)
{
    struct liveness_ctx *ctx = user;
    struct ir_sym       *sym = sym_node->ir;
    struct ir_reg_var   *v   = NULL;

    if (sym->idx >= IR_REG_MAX_VARS) {
        weak_fatal_error("Too many variables (t%lu)", sym->idx);
    }

    v = &ctx->info->vars[sym->idx];

    if (!v->used) {
        /* Referenced without a declaration (globals, SSA
           artifacts). Keep it in memory. */
        v->used        = 1;
        v->memory_only = 1;
        v->reg         = -1;
        v->start       = -1;
        v->end         = -1;

        if (sym->idx + 1 > ctx->info->vars_count) {
            ctx->info->vars_count = sym->idx + 1;
        }
    }

    /* Code generator computes the address of such a variable, so
       it has to be in memory. */
    if (sym->addr_of) {
        v->memory_only = 1;
    }
    if (v->start == -1) {
        v->start = ctx->pos;
    }

    local[sym->idx] = ++refs[sym->idx] == 2 && v->end == ctx->pos - 1;

    v->end     = ctx->pos;
    v->weight += ctx->weight;
}

static void live_intervals(
    struct ir_reg_alloc     *info,
    struct reg_alloc_layout *l,
    struct ir_fn_decl       *fn
) {
    struct liveness_ctx ctx = { .info = info };

    memset(refs, 0, sizeof (refs));

    for (uint64_t i = 0; i < info->vars_count; ++i) {
        info->vars[i].start = -1;
        info->vars[i].end   = -1;
    }

    /* Arguments are defined by the prologue. */
    for (struct ir_node *it = fn->args; it; it = it->next) {
        if (it->type != IR_ALLOCA) {
            continue;
        }

        struct ir_alloca *a = it->ir;
        info->vars[a->idx].start = 0;
        info->vars[a->idx].end   = 0;
    }

    for (uint64_t i = 0; i < l->count; ++i) {
        struct ir_node *stmt = l->nodes[i];
        uint64_t        depth = stmt->meta.block_depth;

        ctx.pos = (int) i;
        /* Deeper nesting means more dynamic references, hence a
           worse spill candidate. */
        ctx.weight = 1ULL << (depth > 8 ? 8 : depth);

        visit_stmt_syms(liveness_visitor, &ctx, stmt);
    }

    /* A value live anywhere inside a loop is live across the
       whole loop. Iterate to a fixed point so that nested loops
       are covered too. */
    for (uint64_t round = 0; round < l->count + 1; ++round) {
        bool changed = 0;

        for (uint64_t i = 0; i < l->count; ++i) {
            int to = layout_target_pos(l, l->nodes[i]);

            if (to < 0 || to > (int) i) {
                continue;
            }

            for (uint64_t v = 0; v < info->vars_count; ++v) {
                struct ir_reg_var *var = &info->vars[v];

                if (!var->used || var->start == -1) {
                    continue;
                }

                if (var->start > (int) i || var->end < to) {
                    continue;
                }

                if (var->start > to) {
                    var->start = to;
                    changed    = 1;
                }

                if (var->end < (int) i) {
                    var->end = (int) i;
                    changed  = 1;
                }
            }
        }

        if (!changed) {
            break;
        }
    }
}

/**********************************************
 **       Graph-coloring allocator           **
 **********************************************/

struct interference_graph {
    uint8_t  adj[IR_REG_MAX_VARS][IR_REG_MAX_VARS];
    uint64_t degree[IR_REG_MAX_VARS];
};

/* Big to be a local. One function is colored at a time. */
static struct interference_graph graph;

static bool overlaps(struct ir_reg_var *a, struct ir_reg_var *b)
{
    return a->start <= b->end && b->start <= a->end;
}

static bool is_candidate(struct ir_reg_var *v, enum ir_reg_class class)
{
    return v->used && !v->memory_only && v->class == class && v->start != -1;
}

static void build_graph(struct ir_reg_alloc *info, enum ir_reg_class class)
{
    memset(&graph, 0, sizeof (graph));

    for (uint64_t i = 0; i < info->vars_count; ++i) {
        if (!is_candidate(&info->vars[i], class)) {
            continue;
        }

        for (uint64_t j = i + 1; j < info->vars_count; ++j) {
            if (!is_candidate(&info->vars[j], class)) {
                continue;
            }

            if (!overlaps(&info->vars[i], &info->vars[j])) {
                continue;
            }

            graph.adj[i][j] = 1;
            graph.adj[j][i] = 1;
            graph.degree[i]++;
            graph.degree[j]++;
        }
    }
}

/* Chaitin-Briggs: simplify nodes of insignificant degree, break
   the deadlock by optimistically removing the cheapest node, then
   color in reverse removal order. A node left without a color is
   an actual spill. */
static void color(struct ir_reg_alloc *info, enum ir_reg_class class, uint64_t regs)
{
    uint64_t order[IR_REG_MAX_VARS];
    bool     removed[IR_REG_MAX_VARS] = {0};
    uint64_t count = 0;
    uint64_t total = 0;

    build_graph(info, class);

    for (uint64_t i = 0; i < info->vars_count; ++i) {
        if (is_candidate(&info->vars[i], class)) {
            ++total;
        }
    }

    while (count < total) {
        int64_t pick = -1;

        for (uint64_t i = 0; i < info->vars_count; ++i) {
            if (removed[i] || !is_candidate(&info->vars[i], class)) {
                continue;
            }

            if (graph.degree[i] < regs) {
                pick = (int64_t) i;
                break;
            }
        }

        if (pick == -1) {
            /* Everything left interferes with at least `regs`
               neighbours. Remove the one whose spill costs the
               least: rarely referenced, long living, blocking
               many others. */
            double best = -1.0;

            for (uint64_t i = 0; i < info->vars_count; ++i) {
                if (removed[i] || !is_candidate(&info->vars[i], class)) {
                    continue;
                }

                struct ir_reg_var *v    = &info->vars[i];
                double             cost =
                    (double) (graph.degree[i] + 1) *
                    (double) (v->end - v->start + 1) /
                    (double) (v->weight ? v->weight : 1);

                if (cost > best) {
                    best = cost;
                    pick = (int64_t) i;
                }
            }
        }

        assert(pick != -1 && "Candidate set is not empty");

        removed[pick] = 1;
        order[count++] = (uint64_t) pick;

        for (uint64_t j = 0; j < info->vars_count; ++j) {
            if (graph.adj[pick][j] && !removed[j]) {
                graph.degree[j]--;
            }
        }
    }

    /* Select phase. */
    for (int64_t i = (int64_t) count - 1; i >= 0; --i) {
        uint64_t v = order[i];
        bool     taken[IR_REG_MAX_REGS] = {0};

        for (uint64_t j = 0; j < info->vars_count; ++j) {
            if (!graph.adj[v][j]) {
                continue;
            }

            int reg = info->vars[j].reg;
            if (reg >= 0 && reg < IR_REG_MAX_REGS) {
                taken[reg] = 1;
            }
        }

        info->vars[v].reg = -1;

        for (uint64_t r = 0; r < regs && r < IR_REG_MAX_REGS; ++r) {
            if (!taken[r]) {
                info->vars[v].reg = (int) r;
                break;
            }
        }

        info->vars[v].spilled = info->vars[v].reg == -1;
    }
}

/**********************************************
 **       Register -> IR assignment          **
 **********************************************/

static void mark_used(struct ir_reg_alloc *info, enum ir_reg_class class, int reg)
{
    if (reg < 0 || reg >= 32) {
        return;
    }

    if (class == IR_REG_CLASS_FLOAT) {
        info->float_used |= 1u << reg;
    } else {
        info->int_used |= 1u << reg;
    }
}

static void ir_insert_before(struct ir_node *curr, struct ir_node *new)
{
    struct ir_node *prev = curr->prev;

    if (prev) {
        prev->next = new;
    }

    new->prev  = prev;
    new->next  = curr;
    curr->prev = new;

    memcpy(&new->meta, &curr->meta, sizeof (struct meta));
}

static void ir_insert_after(struct ir_node *curr, struct ir_node *new)
{
    struct ir_node *next = curr->next;

    curr->next = new;
    new->prev  = curr;
    new->next  = next;

    if (next) {
        next->prev = new;
    }

    memcpy(&new->meta, &curr->meta, sizeof (struct meta));
}

/* Scratch registers handed out inside a single statement. */
struct assign_ctx {
    struct ir_reg_alloc *info;
    struct ir_fn_decl   *fn;
    struct ir_node      *stmt;
    /* Variable -> scratch register, for the statement being
       rewritten. Several references to one variable share a
       single reload. */
    int                  scratch_of[IR_REG_MAX_VARS];
    /* Variable was already reloaded by this statement. */
    bool                 loaded[IR_REG_MAX_VARS];
    uint64_t             taken[2];
    struct ir_node      *def;
};

static int scratch_claim(struct assign_ctx *ctx, enum ir_reg_class class)
{
    uint64_t regs = class == IR_REG_CLASS_FLOAT
        ? ctx->info->float_regs
        : ctx->info->int_regs;

    if (ctx->taken[class] >= IR_REG_SCRATCH) {
        return -1;
    }

    return (int) (regs + ctx->taken[class]++);
}

static void assign_visitor(void *user, struct ir_node *sym_node, bool is_def)
{
    struct assign_ctx   *ctx  = user;
    struct ir_reg_alloc *info = ctx->info;
    struct ir_sym       *sym  = sym_node->ir;
    struct ir_reg_var   *v    = NULL;
    bool                 fp   = 0;

    if (sym->idx >= info->vars_count) {
        return;
    }

    v  = &info->vars[sym->idx];
    fp = v->class == IR_REG_CLASS_FLOAT;

    if (v->memory_only) {
        return;
    }

    if (!v->spilled) {
        sym_node->claimed_reg = v->reg;
        return;
    }

    /* Spilled: the value lives in memory and is brought into a
       scratch register around the statement. */
    if (ctx->scratch_of[sym->idx] == -1) {
        int reg = scratch_claim(ctx, v->class);

        if (reg == -1) {
            /* Out of scratch registers. The code generator
               addresses the slot directly. */
            return;
        }

        ctx->scratch_of[sym->idx] = reg;
        mark_used(info, v->class, reg);
    }

    /* A definition does not read the old value, every other
       reference does. */
    if (!is_def && !ctx->loaded[sym->idx]) {
        struct ir_node *reload = ir_pop_init(
            ctx->scratch_of[sym->idx], sym->idx, fp
        );

        ir_insert_before(ctx->stmt, reload);

        if (ctx->fn->body == ctx->stmt) {
            ctx->fn->body = reload;
        }

        ctx->loaded[sym->idx] = 1;
        ++info->reloads;
    }

    sym_node->claimed_reg = ctx->scratch_of[sym->idx];

    if (is_def) {
        ctx->def = sym_node;
    }
}

static bool is_jump_target(struct reg_alloc_layout *l, struct ir_node *stmt)
{
    for (uint64_t i = 0; i < l->count; ++i) {
        int to = layout_target_pos(l, l->nodes[i]);

        if (to >= 0 && l->nodes[to] == stmt) {
            return 1;
        }
    }

    return 0;
}

static void assign_registers(
    struct ir_reg_alloc     *info,
    struct reg_alloc_layout *l,
    struct ir_fn_decl       *fn
) {
    struct ir_node *it  = fn->body;
    struct ir_node *fwd = NULL;

    for (uint64_t i = 0; i < info->vars_count; ++i) {
        struct ir_reg_var *v = &info->vars[i];

        if (v->used && !v->memory_only && !v->spilled && v->reg >= 0) {
            mark_used(info, v->class, v->reg);
        }
    }

    /* Home register of every allocation. */
    for (struct ir_node *arg = fn->args; arg; arg = arg->next) {
        if (arg->type != IR_ALLOCA) {
            continue;
        }

        struct ir_alloca  *a = arg->ir;
        struct ir_reg_var *v = &info->vars[a->idx];

        if (!v->memory_only && !v->spilled && v->reg >= 0) {
            arg->claimed_reg = v->reg;
        }
    }

    while (it) {
        struct ir_node   *next = it->next;
        struct assign_ctx ctx  = { .info = info, .fn = fn, .stmt = it };

        if (it->type == IR_ALLOCA) {
            struct ir_alloca  *a = it->ir;
            struct ir_reg_var *v = &info->vars[a->idx];

            if (!v->memory_only && !v->spilled && v->reg >= 0) {
                it->claimed_reg = v->reg;
            }

            it = next;
            continue;
        }

        memset(ctx.scratch_of, 0xFF, sizeof (ctx.scratch_of));

        if (fwd) {
            uint64_t idx = ((struct ir_sym *) fwd->ir)->idx;
            bool     fp  = info->vars[idx].class == IR_REG_CLASS_FLOAT;

            ctx.scratch_of[idx] = fwd->claimed_reg;
            ctx.loaded[idx]     = 1;
            ctx.taken[info->vars[idx].class] =
                fwd->claimed_reg - (fp ? info->float_regs : info->int_regs) + 1;
            fwd = NULL;
        }

        visit_stmt_syms(assign_visitor, &ctx, it);

        if (ctx.def) {
            uint64_t idx = ((struct ir_sym *) ctx.def->ir)->idx;
            bool     fp  = info->vars[idx].class == IR_REG_CLASS_FLOAT;

            if (local[idx] && !is_jump_target(l, next)) {
                fwd = ctx.def;
            } else {
                ir_insert_after(it, ir_push_init(ctx.def->claimed_reg, idx, fp));
                ++info->spills;
            }
        }

        it = next;
    }
}

/**********************************************
 **                Traversal                 **
 **********************************************/

void ir_reg_alloc_dump(FILE *stream, struct ir_fn_decl *fn)
{
    const struct ir_reg_alloc *info = ir_reg_alloc_info(fn);

    if (!info) {
        fprintf(stream, "`%s` is not register allocated\n", fn->name);
        return;
    }

    fprintf(
        stream,
        "fun %s: %lu integer, %lu floating point registers, "
        "%lu spills, %lu reloads\n",
        fn->name, info->int_regs, info->float_regs,
        info->spills, info->reloads
    );

    for (uint64_t i = 0; i < info->vars_count; ++i) {
        const struct ir_reg_var *v = &info->vars[i];

        if (!v->used || v->start == -1) {
            continue;
        }

        fprintf(
            stream, "  t%-3lu %-5s [%3d, %3d] weight %-4lu ",
            i,
            v->class == IR_REG_CLASS_FLOAT ? "float" : "int",
            v->start, v->end, v->weight
        );

        if (v->memory_only) {
            fprintf(stream, "memory\n");
        } else if (v->spilled) {
            fprintf(stream, "spilled\n");
        } else {
            fprintf(stream, "#reg%d\n", v->reg);
        }
    }
}

void ir_reg_alloc_fn(struct ir_fn_decl *fn, uint64_t int_regs, uint64_t float_regs)
{
    struct ir_reg_alloc     *info   = reg_alloc_info_of(fn, /*create=*/1);
    struct reg_alloc_layout *layout = weak_calloc(1, sizeof (*layout));

    memset(info, 0, sizeof (*info));
    info->int_regs   = int_regs   > IR_REG_MAX_REGS ? IR_REG_MAX_REGS : int_regs;
    info->float_regs = float_regs > IR_REG_MAX_REGS ? IR_REG_MAX_REGS : float_regs;

    layout_build(layout, fn);
    collect_vars(info, fn);
    live_intervals(info, layout, fn);

    color(info, IR_REG_CLASS_INT,   info->int_regs);
    color(info, IR_REG_CLASS_FLOAT, info->float_regs);

    assign_registers(info, layout, fn);

    weak_free(layout);
}

/* Whether every variable of function fits into allocator
   tables. */
static bool fn_fits(struct ir_fn_decl *fn)
{
    struct ir_node *lists[2] = { fn->args, fn->body };

    for (int l = 0; l < 2; ++l) {
        for (struct ir_node *it = lists[l]; it; it = it->next) {
            uint64_t idx = 0;
            if (it->type == IR_ALLOCA)
                idx = ((struct ir_alloca *) it->ir)->idx;
            else if (it->type == IR_ALLOCA_ARRAY)
                idx = ((struct ir_alloca_array *) it->ir)->idx;
            if (idx >= IR_REG_MAX_VARS)
                return 0;
        }
    }
    return 1;
}

void ir_reg_alloc(struct ir_unit *unit, uint64_t int_regs, uint64_t float_regs)
{
    ir_reg_alloc_reset();

    for (struct ir_node *it = unit->fn_decls; it; it = it->next) {
        /* Too big function keeps all variables in memory. */
        if (!fn_fits(it->ir))
            continue;
        ir_reg_alloc_fn(it->ir, int_regs, float_regs);
    }
}
