/* coalesce.c - Removal of redundant copies between variables.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/opt/opt.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ssa.h"
#include "util/alloc.h"
#include "util/compiler.h"
#include <stdio.h>
#include <string.h>

#define NONE UINT64_MAX

struct coalesce_var {
    struct ir_alloca *alloca;
    bool              param;
    bool              pinned;
};

struct coalesce_func {
    struct ir_fn_decl   *decl;
    struct ir_node     **stmts;
    uint64_t            *jumps;
    bool                *target;
    uint64_t             count;
    struct coalesce_var *vars;
    uint64_t             vars_count;
    bool                 supported;
};

static bool coalesce_changed;

typedef void (*sym_fn_t)(struct coalesce_func *f, struct ir_sym *sym, void *arg);

static void coalesce_expr_syms(struct coalesce_func *f, struct ir_node *ir, sym_fn_t fn, void *arg)
{
    if (!ir) {
        return;
    }

    switch (ir->type) {
    case IR_SYM:
        fn(f, ir->ir, arg);
        break;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        coalesce_expr_syms(f, bin->lhs, fn, arg);
        coalesce_expr_syms(f, bin->rhs, fn, arg);
        break;
    }
    case IR_FN_CALL:
        for (struct ir_node *it = ((struct ir_fn_call *) ir->ir)->args; it; it = it->next) {
            coalesce_expr_syms(f, it, fn, arg);
        }
        break;
    case IR_IMM:
    case IR_STRING:
    case IR_ADDR:
        break;
    default:
        f->supported = 0;
        break;
    }
}

static struct ir_sym *coalesce_stmt_def(struct ir_node *ir)
{
    if (ir->type != IR_STORE) {
        return NULL;
    }

    struct ir_sym *dst = ((struct ir_store *) ir->ir)->idx->ir;
    return dst->deref ? NULL : dst;
}

static void coalesce_stmt_uses(struct coalesce_func *f, struct ir_node *ir, sym_fn_t fn, void *arg)
{
    switch (ir->type) {
    case IR_STORE: {
        struct ir_store *store = ir->ir;
        struct ir_sym   *dst   = store->idx->ir;

        coalesce_expr_syms(f, store->body, fn, arg);
        if (dst->deref) {
            fn(f, dst, arg);
        }
        break;
    }
    case IR_COND:
        coalesce_expr_syms(f, ((struct ir_cond *) ir->ir)->cond, fn, arg);
        break;
    case IR_RET:
        coalesce_expr_syms(f, ((struct ir_ret *) ir->ir)->body, fn, arg);
        break;
    case IR_FN_CALL:
        coalesce_expr_syms(f, ir, fn, arg);
        break;
    case IR_ALLOCA:
    case IR_ALLOCA_ARRAY:
    case IR_JUMP:
        break;
    default:
        f->supported = 0;
        break;
    }
}

static void coalesce_pin(struct coalesce_func *f, struct ir_sym *sym, unused void *arg)
{
    if (sym->addr_of && sym->idx < f->vars_count) {
        f->vars[sym->idx].pinned = 1;
    }
}

struct coalesce_query {
    uint64_t idx;
    bool     found;
};

static void coalesce_match(unused struct coalesce_func *f, struct ir_sym *sym, void *arg)
{
    struct coalesce_query *q = arg;
    q->found |= sym->idx == q->idx;
}

static bool coalesce_uses(struct coalesce_func *f, struct ir_node *ir, uint64_t idx)
{
    struct coalesce_query q = { .idx = idx };
    coalesce_stmt_uses(f, ir, coalesce_match, &q);
    return q.found;
}

static bool coalesce_defines(struct ir_node *ir, uint64_t idx)
{
    struct ir_sym *def = coalesce_stmt_def(ir);
    return def && def->idx == idx;
}

static uint64_t coalesce_position(struct coalesce_func *f, struct ir_node *ir)
{
    for (uint64_t i = 0; i < f->count; ++i) {
        if (f->stmts[i] == ir) {
            return i;
        }
    }
    return NONE;
}

static void coalesce_var_add(struct coalesce_func *f, struct ir_node *ir, bool param)
{
    if (ir->type != IR_ALLOCA) {
        return;
    }

    struct ir_alloca *alloca = ir->ir;

    if (alloca->idx >= f->vars_count) {
        uint64_t n = alloca->idx + 1;
        f->vars = weak_realloc(f->vars, n * sizeof (*f->vars));
        memset(f->vars + f->vars_count, 0, (n - f->vars_count) * sizeof (*f->vars));
        f->vars_count = n;
    }

    f->vars[alloca->idx].alloca = alloca;
    f->vars[alloca->idx].param  = param;
}

static void coalesce_fn_load(struct coalesce_func *f, struct ir_fn_decl *decl)
{
    memset(f, 0, sizeof (*f));
    f->decl      = decl;
    f->supported = 1;

    for (struct ir_node *it = decl->args; it; it = it->next) {
        coalesce_var_add(f, it, 1);
    }

    for (struct ir_node *it = decl->body; it; it = it->next) {
        coalesce_var_add(f, it, 0);
        ++f->count;
    }

    f->stmts  = weak_calloc(f->count + 1, sizeof (*f->stmts));
    f->jumps  = weak_calloc(f->count + 1, sizeof (*f->jumps));
    f->target = weak_calloc(f->count + 1, sizeof (*f->target));

    uint64_t i = 0;
    for (struct ir_node *it = decl->body; it; it = it->next) {
        f->stmts[i++] = it;
    }

    for (i = 0; i < f->count; ++i) {
        struct ir_node *it = f->stmts[i];

        f->jumps[i] = NONE;
        if (it->type == IR_JUMP) {
            f->jumps[i] = coalesce_position(f, ((struct ir_jump *) it->ir)->target);
        }
        if (it->type == IR_COND) {
            f->jumps[i] = coalesce_position(f, ((struct ir_cond *) it->ir)->target);
        }
        if (f->jumps[i] != NONE) {
            f->target[f->jumps[i]] = 1;
        }

        coalesce_stmt_uses(f, it, coalesce_pin, NULL);
    }
}

static void coalesce_fn_free(struct coalesce_func *f)
{
    weak_free(f->stmts);
    weak_free(f->jumps);
    weak_free(f->target);
    weak_free(f->vars);
}

static bool coalesce_candidate(struct coalesce_func *f, uint64_t idx)
{
    if (idx >= f->vars_count || !f->vars[idx].alloca || f->vars[idx].pinned) {
        return 0;
    }

    struct ir_alloca *a = f->vars[idx].alloca;

    if (a->ptr_depth > 0) {
        return 1;
    }

    switch (a->dt) {
    case D_T_BOOL:
    case D_T_CHAR:
    case D_T_UCHAR:
    case D_T_SHORT:
    case D_T_USHORT:
    case D_T_INT:
    case D_T_UINT:
    case D_T_FLOAT:
    case D_T_DOUBLE:
    case D_T_LONG:
    case D_T_ULONG:
        return 1;
    default:
        return 0;
    }
}

static bool coalesce_same_type(struct coalesce_func *f, uint64_t a, uint64_t b,
                               const struct ir_sym *a_sym, const struct ir_sym *b_sym)
{
    return coalesce_candidate(f, a) && coalesce_candidate(f, b) &&
           f->vars[a].alloca->dt        == f->vars[b].alloca->dt &&
           f->vars[a].alloca->ptr_depth == f->vars[b].alloca->ptr_depth &&
           memcmp(&a_sym->type_info, &b_sym->type_info, sizeof (a_sym->type_info)) == 0;
}

static bool coalesce_plain(struct ir_node *ir)
{
    if (ir->type != IR_SYM) {
        return 0;
    }

    struct ir_sym *sym = ir->ir;
    return !sym->deref && !sym->addr_of;
}

static uint64_t coalesce_sym_of(struct ir_node *ir)
{
    return ((struct ir_sym *) ir->ir)->idx;
}

static bool *coalesce_live_in(struct coalesce_func *f, uint64_t idx)
{
    bool *in      = weak_calloc(f->count + 1, sizeof (*in));
    bool  changed = 1;

    while (changed) {
        changed = 0;

        for (uint64_t i = f->count; i-- > 0;) {
            struct ir_node *it  = f->stmts[i];
            bool            out = 0;

            if (it->type != IR_JUMP && it->type != IR_RET) {
                out |= in[i + 1];
            }
            if (f->jumps[i] != NONE) {
                out |= in[f->jumps[i]];
            }

            bool now = coalesce_uses(f, it, idx) || (out && !coalesce_defines(it, idx));

            changed |= now != in[i];
            in[i] = now;
        }
    }

    return in;
}

static bool coalesce_live_out(struct coalesce_func *f, const bool *in, uint64_t i)
{
    struct ir_node *it = f->stmts[i];

    return (it->type != IR_JUMP && it->type != IR_RET && in[i + 1]) ||
           (f->jumps[i] != NONE && in[f->jumps[i]]);
}

/* Is `b` alive when `a` is written? */
static bool coalesce_clobbers(struct coalesce_func *f, uint64_t a, uint64_t b, bool *in_b)
{
    for (uint64_t i = 0; i < f->count; ++i) {
        struct ir_node *it = f->stmts[i];

        if (!coalesce_defines(it, a) || !coalesce_live_out(f, in_b, i)) {
            continue;
        }

        struct ir_node *body = ((struct ir_store *) it->ir)->body;

        if (!coalesce_plain(body) || coalesce_sym_of(body) != b) {
            return 1;
        }
    }

    return 0;
}

static bool coalesce_interfere(struct coalesce_func *f, uint64_t a, uint64_t b)
{
    bool *in_a = coalesce_live_in(f, a);
    bool *in_b = coalesce_live_in(f, b);
    bool  res  = coalesce_clobbers(f, a, b, in_b) || coalesce_clobbers(f, b, a, in_a) ||
                 (f->vars[a].param && in_b[0]) ||
                 (f->vars[b].param && in_a[0]);

    weak_free(in_a);
    weak_free(in_b);
    return res;
}

static bool coalesce_is_bool(struct coalesce_func *f, uint64_t idx, int depth)
{
    bool defined = 0;

    if (depth > 8 || !coalesce_candidate(f, idx) || f->vars[idx].param) {
        return 0;
    }

    for (uint64_t i = 0; i < f->count; ++i) {
        if (!coalesce_defines(f->stmts[i], idx)) {
            continue;
        }

        struct ir_node *body = ((struct ir_store *) f->stmts[i]->ir)->body;
        defined = 1;

        if (coalesce_plain(body) && coalesce_is_bool(f, coalesce_sym_of(body), depth + 1)) {
            continue;
        }

        if (body->type != IR_BIN) {
            return 0;
        }

        switch (((struct ir_bin *) body->ir)->op) {
        case TOK_EQ:
        case TOK_NEQ:
        case TOK_LT:
        case TOK_LE:
        case TOK_GT:
        case TOK_GE:
            break;
        default:
            return 0;
        }
    }

    return defined;
}

/* a = b != 0  -->  a = b */
static bool coalesce_simplify_bool(struct coalesce_func *f, struct ir_node *ir)
{
    if (!coalesce_stmt_def(ir)) {
        return 0;
    }

    struct ir_store *store = ir->ir;

    if (store->body->type != IR_BIN) {
        return 0;
    }

    struct ir_bin *bin = store->body->ir;

    if (bin->op != TOK_NEQ || !coalesce_plain(bin->lhs) || bin->rhs->type != IR_IMM) {
        return 0;
    }

    struct ir_imm *imm = bin->rhs->ir;

    if (imm->type != IMM_INT || imm->imm.__int != 0 || !coalesce_is_bool(f, coalesce_sym_of(bin->lhs), 0)) {
        return 0;
    }

    struct ir_node *value = bin->lhs;
    bin->lhs = ir_imm_int_init(0);
    ir_node_cleanup(store->body);
    store->body = value;
    return 1;
}

really_inline static void coalesce_remove(struct ir_fn_decl *decl, struct ir_node *ir)
{
    ir_stmt_remove(decl, ir);
    coalesce_changed = 1;
}

/* a = expr; b = a  -->  b = expr */
static bool coalesce_forward(struct coalesce_func *f, uint64_t i)
{
    struct ir_node *it   = f->stmts[i];
    struct ir_node *next = i + 1 < f->count ? f->stmts[i + 1] : NULL;

    if (!next || !coalesce_stmt_def(it) || !coalesce_stmt_def(next) || f->target[i + 1]) {
        return 0;
    }

    struct ir_store *def  = it->ir;
    struct ir_store *copy = next->ir;
    uint64_t         a    = coalesce_stmt_def(it)->idx;

    if (!coalesce_plain(copy->body) || coalesce_sym_of(copy->body) != a ||
        !coalesce_same_type(f, a, coalesce_stmt_def(next)->idx,
                            coalesce_stmt_def(it), coalesce_stmt_def(next))) {
        return 0;
    }

    bool *in   = coalesce_live_in(f, a);
    bool  dead = !coalesce_live_out(f, in, i + 1) || coalesce_stmt_def(next)->idx == a;
    weak_free(in);

    if (!dead) {
        return 0;
    }

    struct ir_node *tmp = copy->body;
    copy->body = def->body;
    def->body  = tmp;
    coalesce_remove(f->decl, it);
    return 1;
}

struct coalesce_rename {
    uint64_t from;
    uint64_t to;
};

static void coalesce_rename_sym(unused struct coalesce_func *f, struct ir_sym *sym, void *arg)
{
    struct coalesce_rename *r = arg;

    if (sym->idx == r->from) {
        sym->idx = r->to;
    }
}

static bool coalesce(struct coalesce_func *f, struct ir_node *ir)
{
    if (!coalesce_stmt_def(ir)) {
        return 0;
    }

    struct ir_store *store = ir->ir;

    if (!coalesce_plain(store->body)) {
        return 0;
    }

    uint64_t dst = coalesce_stmt_def(ir)->idx;
    uint64_t src = coalesce_sym_of(store->body);

    if (dst == src) {
        coalesce_remove(f->decl, ir);
        return 1;
    }

    if (!coalesce_same_type(f, dst, src, coalesce_stmt_def(ir), store->body->ir) ||
        (f->vars[dst].param && f->vars[src].param) ||
        coalesce_interfere(f, dst, src)) {
        return 0;
    }

    bool          keep_dst = f->vars[dst].param || (!f->vars[src].param && dst < src);
    struct coalesce_rename r        = {
        .from = keep_dst ? src : dst,
        .to   = keep_dst ? dst : src
    };

    for (uint64_t i = 0; i < f->count; ++i) {
        struct ir_sym *def = coalesce_stmt_def(f->stmts[i]);

        coalesce_stmt_uses(f, f->stmts[i], coalesce_rename_sym, &r);
        if (def) {
            coalesce_rename_sym(f, def, &r);
        }
    }

    coalesce_remove(f->decl, ir);
    return 1;
}

static bool coalesce_step(struct coalesce_func *f)
{
    for (uint64_t i = 0; i < f->count; ++i) {
        if (coalesce_simplify_bool(f, f->stmts[i]) || coalesce_forward(f, i) || coalesce(f, f->stmts[i])) {
            return 1;
        }
    }
    return 0;
}

static void coalesce_allocas_remove(struct coalesce_func *f)
{
    for (uint64_t i = 0; i < f->count; ++i) {
        struct ir_node *it = f->stmts[i];

        if (it->type != IR_ALLOCA) {
            continue;
        }

        uint64_t idx  = ((struct ir_alloca *) it->ir)->idx;
        bool     used = 0;

        for (uint64_t k = 0; k < f->count; ++k) {
            used |= coalesce_defines(f->stmts[k], idx) || coalesce_uses(f, f->stmts[k], idx);
        }

        if (!used) {
            coalesce_remove(f->decl, it);
        }
    }
}

static void coalesce_fn(struct ir_fn_decl *decl)
{
    bool changed = 1;

    while (changed) {
        struct coalesce_func f;

        coalesce_fn_load(&f, decl);
        changed = f.supported && coalesce_step(&f);

        if (!changed && f.supported) {
            coalesce_allocas_remove(&f);
        }

        coalesce_fn_free(&f);
    }
}

void ir_opt_coalesce(struct ir_unit *ir)
{
    for (struct ir_node *it = ir->fn_decls; it; it = it->next) {
        coalesce_changed = 0;
        coalesce_fn(it->ir);
        if (coalesce_changed) {
            ir_ssa_rebuild_fn(it->ir);
        }
    }

}
