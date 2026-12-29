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
#include "util/hashmap.h"
#include "util/vector.h"
#include <stdio.h>
#include <string.h>

#define NONE UINT64_MAX

struct coalesce_var {
    struct ir_alloca *alloca;
    struct ir_node   *stmt;
    bool              param;
    bool              pinned;
};

typedef vector_t(uint64_t) coalesce_idxs_t;

/* Statements are numbered once, removed ones become NULL. Order of
   the rest is kept by `next` and `prev`, `count` is the end. */
struct coalesce_func {
    struct ir_fn_decl   *decl;
    struct ir_node     **stmts;
    uint64_t            *next;
    uint64_t            *prev;
    uint64_t             first;
    /* Target of jump or condition. */
    uint64_t            *jumps;
    /* Statements, which jump to the statement. */
    coalesce_idxs_t     *jumpers;
    uint64_t             count;
    /* Statements, where variable was used or defined. Some of them
       may be removed or rewritten since then. */
    coalesce_idxs_t     *occurs;
    /* Statements, where variable is live, contain number of the
       last query. */
    uint32_t            *live[2];
    uint32_t             live_query;
    coalesce_idxs_t      work;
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

struct coalesce_occurrence {
    uint64_t i;
};

static void coalesce_occur(struct coalesce_func *f, struct ir_sym *sym, void *arg)
{
    uint64_t i = ((struct coalesce_occurrence *) arg)->i;

    if (sym->idx >= f->vars_count) {
        return;
    }

    coalesce_idxs_t *o = &f->occurs[sym->idx];
    if (o->count == 0 || vector_back(*o) != i) {
        vector_push_back(*o, i);
    }
}

static void coalesce_occurs_add(struct coalesce_func *f, uint64_t i)
{
    struct coalesce_occurrence o   = { .i = i };
    struct ir_sym             *def = coalesce_stmt_def(f->stmts[i]);

    coalesce_stmt_uses(f, f->stmts[i], coalesce_occur, &o);
    if (def) {
        coalesce_occur(f, def, &o);
    }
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
    f->vars[alloca->idx].stmt   = ir;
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

    f->stmts   = weak_calloc(f->count + 1, sizeof (*f->stmts));
    f->next    = weak_calloc(f->count + 1, sizeof (*f->next));
    f->prev    = weak_calloc(f->count + 1, sizeof (*f->prev));
    f->jumps   = weak_calloc(f->count + 1, sizeof (*f->jumps));
    f->jumpers = weak_calloc(f->count + 1, sizeof (*f->jumpers));
    f->live[0] = weak_calloc(f->count + 1, sizeof (*f->live[0]));
    f->live[1] = weak_calloc(f->count + 1, sizeof (*f->live[1]));
    f->occurs  = weak_calloc(f->vars_count + 1, sizeof (*f->occurs));

    hashmap_t positions = {0};
    hashmap_reset_mixed(&positions, f->count + 1);

    uint64_t i = 0;
    for (struct ir_node *it = decl->body; it; it = it->next) {
        hashmap_put(&positions, (uint64_t) it, i);
        f->stmts[i] = it;
        f->next[i]  = i + 1;
        f->prev[i]  = i == 0 ? NONE : i - 1;
        ++i;
    }
    f->prev[f->count] = f->count == 0 ? NONE : f->count - 1;

    for (i = 0; i < f->count; ++i) {
        struct ir_node *it     = f->stmts[i];
        struct ir_node *target = NULL;

        if (it->type == IR_JUMP) {
            target = ((struct ir_jump *) it->ir)->target;
        }
        if (it->type == IR_COND) {
            target = ((struct ir_cond *) it->ir)->target;
        }

        bool     ok  = 0;
        uint64_t pos = target ? hashmap_get(&positions, (uint64_t) target, &ok) : 0;

        f->jumps[i] = ok ? pos : NONE;
        if (ok) {
            vector_push_back(f->jumpers[pos], i);
        }

        coalesce_stmt_uses(f, it, coalesce_pin, NULL);
        coalesce_occurs_add(f, i);
    }

    hashmap_destroy(&positions);
}

static void coalesce_fn_free(struct coalesce_func *f)
{
    for (uint64_t i = 0; i <= f->count; ++i) {
        vector_free(f->jumpers[i]);
    }
    for (uint64_t i = 0; i <= f->vars_count; ++i) {
        vector_free(f->occurs[i]);
    }
    vector_free(f->work);
    weak_free(f->stmts);
    weak_free(f->next);
    weak_free(f->prev);
    weak_free(f->jumps);
    weak_free(f->jumpers);
    weak_free(f->live[0]);
    weak_free(f->live[1]);
    weak_free(f->occurs);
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

/* Does control go to the next statement? */
static bool coalesce_falls(struct ir_node *ir)
{
    return ir->type != IR_JUMP && ir->type != IR_RET;
}

static void coalesce_live_push(struct coalesce_func *f, uint32_t *live, uint64_t i)
{
    if (live[i] != f->live_query) {
        live[i] = f->live_query;
        vector_push_back(f->work, i);
    }
}

/* Mark statements, before which variable is live, walking back
   from its uses. */
static void coalesce_live_in(struct coalesce_func *f, uint64_t idx, uint32_t *live)
{
    vector_clear(f->work);

    vector_foreach(f->occurs[idx], k) {
        uint64_t i = vector_at(f->occurs[idx], k);
        if (f->stmts[i] && coalesce_uses(f, f->stmts[i], idx)) {
            coalesce_live_push(f, live, i);
        }
    }

    while (f->work.count > 0) {
        uint64_t i = vector_back(f->work);
        uint64_t p = f->prev[i];
        --f->work.count;

        if (p != NONE && coalesce_falls(f->stmts[p]) && !coalesce_defines(f->stmts[p], idx)) {
            coalesce_live_push(f, live, p);
        }
        vector_foreach(f->jumpers[i], k) {
            uint64_t j = vector_at(f->jumpers[i], k);
            if (!coalesce_defines(f->stmts[j], idx)) {
                coalesce_live_push(f, live, j);
            }
        }
    }
}

static bool coalesce_live_out(struct coalesce_func *f, const uint32_t *live, uint64_t i)
{
    return (coalesce_falls(f->stmts[i]) && live[f->next[i]] == f->live_query) ||
           (f->jumps[i] != NONE && live[f->jumps[i]] == f->live_query);
}

/* Is `b` alive when `a` is written? */
static bool coalesce_clobbers(struct coalesce_func *f, uint64_t a, uint64_t b, const uint32_t *live_b)
{
    vector_foreach(f->occurs[a], k) {
        uint64_t        i  = vector_at(f->occurs[a], k);
        struct ir_node *it = f->stmts[i];

        if (!it || !coalesce_defines(it, a) || !coalesce_live_out(f, live_b, i)) {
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
    uint32_t *live_a = f->live[0];
    uint32_t *live_b = f->live[1];

    ++f->live_query;
    coalesce_live_in(f, a, live_a);
    coalesce_live_in(f, b, live_b);

    return coalesce_clobbers(f, a, b, live_b) || coalesce_clobbers(f, b, a, live_a) ||
           (f->vars[a].param && live_b[f->first] == f->live_query) ||
           (f->vars[b].param && live_a[f->first] == f->live_query);
}

static bool coalesce_is_bool(struct coalesce_func *f, uint64_t idx, int depth)
{
    bool defined = 0;

    if (depth > 8 || !coalesce_candidate(f, idx) || f->vars[idx].param) {
        return 0;
    }

    vector_foreach(f->occurs[idx], k) {
        uint64_t i = vector_at(f->occurs[idx], k);

        if (!f->stmts[i] || !coalesce_defines(f->stmts[i], idx)) {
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

static void coalesce_remove(struct coalesce_func *f, uint64_t i)
{
    uint64_t next = f->next[i];
    uint64_t prev = f->prev[i];

    ir_stmt_remove(f->decl, f->stmts[i]);
    f->stmts[i] = NULL;

    f->prev[next] = prev;
    if (prev != NONE) {
        f->next[prev] = next;
    } else {
        f->first = next;
    }

    /* Jumps land on the next statement, see ir_stmt_remove(). */
    vector_foreach(f->jumpers[i], k) {
        uint64_t j = vector_at(f->jumpers[i], k);
        f->jumps[j] = next == f->count ? NONE : next;
        if (next != f->count) {
            vector_push_back(f->jumpers[next], j);
        }
    }
    vector_clear(f->jumpers[i]);

    coalesce_changed = 1;
}

/* a = expr; b = a  -->  b = expr */
static bool coalesce_forward(struct coalesce_func *f, uint64_t i)
{
    struct ir_node *it   = f->stmts[i];
    uint64_t        n    = f->next[i];
    struct ir_node *next = n < f->count ? f->stmts[n] : NULL;

    if (!next || !coalesce_stmt_def(it) || !coalesce_stmt_def(next) || f->jumpers[n].count > 0) {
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

    ++f->live_query;
    coalesce_live_in(f, a, f->live[0]);

    if (coalesce_live_out(f, f->live[0], n) && coalesce_stmt_def(next)->idx != a) {
        return 0;
    }

    struct ir_node *tmp = copy->body;
    copy->body = def->body;
    def->body  = tmp;
    coalesce_remove(f, i);
    coalesce_occurs_add(f, n);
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

static bool coalesce(struct coalesce_func *f, uint64_t at)
{
    struct ir_node *ir = f->stmts[at];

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
        coalesce_remove(f, at);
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

    vector_foreach(f->occurs[r.from], k) {
        uint64_t i = vector_at(f->occurs[r.from], k);
        if (!f->stmts[i]) {
            continue;
        }

        struct ir_sym *def = coalesce_stmt_def(f->stmts[i]);

        vector_push_back(f->occurs[r.to], i);
        coalesce_stmt_uses(f, f->stmts[i], coalesce_rename_sym, &r);
        if (def) {
            coalesce_rename_sym(f, def, &r);
        }
    }

    vector_clear(f->occurs[r.from]);
    coalesce_remove(f, at);
    return 1;
}

/* One pass over function. After change the previous statement is
   visited again, others wait for the next pass. */
static bool coalesce_pass(struct coalesce_func *f)
{
    bool     changed = 0;
    uint64_t i       = f->first;

    while (i < f->count) {
        uint64_t prev = f->prev[i];

        if (coalesce_simplify_bool(f, f->stmts[i])) {
            coalesce_occurs_add(f, i);
        } else if (!coalesce_forward(f, i) && !coalesce(f, i)) {
            i = f->next[i];
            continue;
        }

        changed = 1;
        i = prev == NONE ? f->first : prev;
    }

    return changed;
}

static void coalesce_allocas_remove(struct coalesce_func *f)
{
    for (uint64_t idx = 0; idx < f->vars_count; ++idx) {
        struct ir_node *stmt = f->vars[idx].stmt;
        bool            used = f->vars[idx].param || !stmt;

        vector_foreach(f->occurs[idx], k) {
            struct ir_node *it = f->stmts[vector_at(f->occurs[idx], k)];
            used = used || (it && (coalesce_defines(it, idx) || coalesce_uses(f, it, idx)));
        }

        if (!used) {
            ir_stmt_remove(f->decl, stmt);
            coalesce_changed = 1;
        }
    }
}

static void coalesce_fn(struct ir_fn_decl *decl)
{
    struct coalesce_func f;

    coalesce_fn_load(&f, decl);

    if (f.supported) {
        while (coalesce_pass(&f)) {}
        coalesce_allocas_remove(&f);
    }

    coalesce_fn_free(&f);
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
