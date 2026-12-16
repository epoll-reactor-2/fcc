/* unroll.c - Scalar loops elimination.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* A scalar loop is a counted loop whose body only computes integer
   variables, without branches, calls or memory accesses:

       for (int i = 0; i < n; ++i) {
           r1 += a + b;
           r2 += i;
       }

   Such loops are removed in one of two ways.

   1. Closed form. If every variable carried from one iteration to the
      next is a sum, which grows by an amount independent of other
      sums (but maybe dependent on the counter), the loop computes

          r1 = r1 + (a + b) * M
          r2 = r2 + i * M + M * (M - 1) / 2
          i  = i + M

      where M is the number of iterations, n - i. The loop condition
      is kept to guard this computation, so a loop which runs zero
      times still changes nothing. This works for unknown `n` too.

   2. Full unrolling. Otherwise, if the number of iterations is a
      constant and the unrolled body would have at most
      UNROLL_MAX_STMTS statements, the loop is replaced with that many
      copies of its body.

   Constant folding and data flow optimization then turn the result
   into few statements, often into a single constant. Nested loops
   are handled from the innermost one: once an inner loop is gone,
   the outer one may become scalar in the next round of the pipeline.

   \pre Computed CFG, dominator tree and SSA form (ir_ssa_build()).
        Without them nothing is done.

   Semantics are those of the back ends: one storage slot per symbol,
   32-bit two's complement arithmetic. Sums are computed modulo 2^32
   exactly as the loop would compute them. */

#include "middle_end/opt/opt.h"
#include "middle_end/ir/dom.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/ir/type.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "util/hashmap.h"
#include "util/vector.h"
#include <assert.h>
#include <string.h>

/** Maximum number of statements a loop may produce when unrolled. */
#define UNROLL_MAX_STMTS 2048

/* Limits of the analysis, loops beyond them are left alone. */
#define LIN_MAX_TERMS    16
#define LOOP_MAX_VARS    32

/**********************************************
 **            Linear expressions            **
 **********************************************/
/* c0 + c[0] * atom[0] + c[1] * atom[1] + ...

   An atom is either a variable not changed by the loop (invariant),
   or the value a variable changed by the loop had at the beginning
   of the current iteration. Coefficients wrap around modulo 2^32, as
   the arithmetic they describe. */
struct atom {
    uint64_t sym;
    bool     start;
};

struct lin {
    bool        ok;
    uint32_t    c0;
    int         n;
    struct atom atom[LIN_MAX_TERMS];
    uint32_t    c[LIN_MAX_TERMS];
};

static struct lin lin_const(uint32_t c)
{
    struct lin l = { .ok = 1, .c0 = c };
    return l;
}

static struct lin lin_opaque()
{
    struct lin l = { .ok = 0 };
    return l;
}

static bool atom_eq(struct atom a, struct atom b)
{
    return a.sym == b.sym && a.start == b.start;
}

static void lin_add_term(struct lin *l, struct atom a, uint32_t c)
{
    for (int i = 0; i < l->n; ++i) {
        if (atom_eq(l->atom[i], a)) {
            l->c[i] += c;
            return;
        }
    }

    if (l->n == LIN_MAX_TERMS) {
        l->ok = 0;
        return;
    }

    l->atom[l->n] = a;
    l->c[l->n]    = c;
    ++l->n;
}

static struct lin lin_atom(uint64_t sym, bool start)
{
    struct lin  l = lin_const(0);
    struct atom a = { .sym = sym, .start = start };

    lin_add_term(&l, a, 1);
    return l;
}

/* l + k * r */
static struct lin lin_add(struct lin l, struct lin r, uint32_t k)
{
    if (!l.ok || !r.ok)
        return lin_opaque();

    l.c0 += k * r.c0;

    for (int i = 0; i < r.n; ++i)
        lin_add_term(&l, r.atom[i], k * r.c[i]);

    return l;
}

static struct lin lin_scale(struct lin l, uint32_t k)
{
    return lin_add(lin_const(0), l, k);
}

static bool lin_is_const(struct lin *l)
{
    for (int i = 0; i < l->n; ++i)
        if (l->c[i] != 0)
            return 0;

    return 1;
}

static uint32_t lin_coef(struct lin *l, struct atom a)
{
    for (int i = 0; i < l->n; ++i)
        if (atom_eq(l->atom[i], a))
            return l->c[i];

    return 0;
}

/**********************************************
 **               Loop shape                 **
 **********************************************/
/*      (phi nodes)
    H:  [t = i < n]                 optional, `if t != 0` below
        if i < n goto B             the condition
        jmp E
    B:  body                        stores only
        ...
    J:  jmp H                       back edge
    E:  ... */
struct loop {
    struct ir_node *header;
    struct ir_node *cmp;      /* t = i < n, or NULL. */
    struct ir_node *cond;
    struct ir_node *exit;     /* jmp E */
    struct ir_node *body;     /* B, first statement of the body. */
    struct ir_node *latch;    /* J */
    struct ir_node *after;    /* E */

    /* i < n, or i <= n after normalization. */
    uint64_t        i;
    struct ir_node *n;
    bool            inclusive;

    /* Variables written by the body and their values at the end
       of an iteration. */
    uint64_t        vars_count;
    uint64_t        vars[LOOP_MAX_VARS];
    struct lin      vals[LOOP_MAX_VARS];
    uint64_t        body_stmts;
};

/* Key:   symbol index of a scalar `int` variable whose value is
          changed only by stores to it.
   Value: unused. */
static hashmap_t scalars;

static void scalars_add(struct ir_node *ir)
{
    if (ir->type != IR_ALLOCA)
        return;

    struct ir_alloca *alloca = ir->ir;

    if (alloca->dt == D_T_INT && alloca->ptr_depth == 0)
        hashmap_put(&scalars, alloca->idx, 1);
}

static void scalars_drop_expr(struct ir_node *ir)
{
    if (!ir)
        return;

    switch (ir->type) {
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;
        if (sym->deref || sym->addr_of)
            hashmap_remove(&scalars, sym->idx);
        break;
    }
    case IR_BIN:
        scalars_drop_expr(((struct ir_bin *) ir->ir)->lhs);
        scalars_drop_expr(((struct ir_bin *) ir->ir)->rhs);
        break;
    case IR_FN_CALL:
        for (struct ir_node *a = ((struct ir_fn_call *) ir->ir)->args; a; a = a->next)
            scalars_drop_expr(a);
        break;
    default:
        break;
    }
}

static void scalars_collect(struct ir_fn_decl *decl)
{
    hashmap_reset(&scalars, 128);

    for (struct ir_node *it = decl->args; it; it = it->next)
        scalars_add(it);

    for (struct ir_node *it = decl->body; it; it = it->next)
        scalars_add(it);

    /* Address taken or dereferenced: may change behind our back. */
    for (struct ir_node *it = decl->body; it; it = it->next) {
        switch (it->type) {
        case IR_STORE:
            scalars_drop_expr(((struct ir_store *) it->ir)->idx);
            scalars_drop_expr(((struct ir_store *) it->ir)->body);
            break;
        case IR_COND:
            scalars_drop_expr(((struct ir_cond *) it->ir)->cond);
            break;
        case IR_RET:
            scalars_drop_expr(((struct ir_ret *) it->ir)->body);
            break;
        case IR_FN_CALL:
            scalars_drop_expr(it);
            break;
        default:
            break;
        }
    }
}

static bool scalar_sym(struct ir_node *ir)
{
    if (!ir || ir->type != IR_SYM)
        return 0;

    struct ir_sym *sym = ir->ir;

    return !sym->deref && !sym->addr_of && hashmap_has(&scalars, sym->idx);
}

static bool int_imm(struct ir_node *ir, int32_t *value)
{
    if (!ir || ir->type != IR_IMM)
        return 0;

    struct ir_imm *imm = ir->ir;

    if (imm->type != IMM_INT)
        return 0;

    *value = imm->imm.__int;
    return 1;
}

static bool leaf(struct ir_node *ir)
{
    int32_t v = 0;
    return int_imm(ir, &v) || scalar_sym(ir);
}

static struct ir_node *real_next(struct ir_node *ir)
{
    struct ir_node *it = ir->next;

    while (it && it->type == IR_PHI)
        it = it->next;

    return it;
}

static bool loop_writes(struct loop *l, uint64_t sym, uint64_t *pos)
{
    for (uint64_t k = 0; k < l->vars_count; ++k) {
        if (l->vars[k] == sym) {
            if (pos)
                *pos = k;
            return 1;
        }
    }

    return 0;
}

/* Header: [t = X op Y], if t != 0 / if X op Y, jmp E. */
static bool loop_header(struct loop *l)
{
    struct ir_node *it  = l->header;
    struct ir_bin  *cmp = NULL;

    /* Declarations do nothing (they are left in place). */
    while (it && it->type == IR_ALLOCA)
        it = it->next;

    if (!it)
        return 0;

    if (it->type == IR_STORE && it->next && it->next->type == IR_COND) {
        struct ir_store *store = it->ir;
        struct ir_cond  *cond  = it->next->ir;
        struct ir_bin   *test  = cond->cond->ir;
        int32_t          zero  = 1;

        if (!scalar_sym(store->idx) || store->body->type != IR_BIN)
            return 0;

        if (test->op != TOK_NEQ ||
            !int_imm(test->rhs, &zero) || zero != 0 ||
            test->lhs->type != IR_SYM ||
            ((struct ir_sym *) test->lhs->ir)->idx != ((struct ir_sym *) store->idx->ir)->idx)
            return 0;

        l->cmp = it;
        cmp    = store->body->ir;
        it     = it->next;
    } else if (it->type == IR_COND) {
        cmp = ((struct ir_cond *) it->ir)->cond->ir;
    } else {
        return 0;
    }

    l->cond = it;
    l->exit = it->next;

    if (!l->exit || l->exit->type != IR_JUMP)
        return 0;

    l->body  = l->exit->next;
    l->after = real_next(l->latch);

    if (((struct ir_cond *) l->cond->ir)->target != l->body ||
        ((struct ir_jump *) l->exit->ir)->target != l->after ||
        !l->after)
        return 0;

    /* Normalize to `i < n` or `i <= n`. The roles of operands are
       known once the body is analyzed, see loop_counter(). */
    switch (cmp->op) {
    case TOK_LT: case TOK_LE: case TOK_GT: case TOK_GE:
        break;
    default:
        return 0;
    }

    return leaf(cmp->lhs) && leaf(cmp->rhs);
}

/* Nothing but the back edge and the condition jumps into the loop. */
static bool loop_entries(struct ir_fn_decl *decl, struct loop *l)
{
    hashmap_t inside = {0};
    bool      ok     = 1;

    hashmap_init(&inside, 64);

    for (struct ir_node *it = l->header; it != l->latch->next; it = it->next)
        hashmap_put(&inside, (uint64_t) it, 1);

    for (struct ir_node *it = decl->body; it && ok; it = it->next) {
        struct ir_node *target = NULL;

        if (it->type == IR_JUMP)
            target = ((struct ir_jump *) it->ir)->target;
        else if (it->type == IR_COND)
            target = ((struct ir_cond *) it->ir)->target;
        else
            continue;

        if (!hashmap_has(&inside, (uint64_t) target))
            continue;

        ok = (it == l->latch && target == l->header) ||
             (it == l->cond  && target == l->body);
    }

    hashmap_destroy(&inside);
    return ok;
}

/* Value of a leaf inside the body. */
static struct lin eval_leaf(struct loop *l, struct ir_node *ir, struct lin *env, bool *set)
{
    int32_t  v   = 0;
    uint64_t pos = 0;

    if (int_imm(ir, &v))
        return lin_const((uint32_t) v);

    uint64_t sym = ((struct ir_sym *) ir->ir)->idx;

    if (loop_writes(l, sym, &pos))
        return set[pos] ? env[pos] : lin_atom(sym, 1);

    return lin_atom(sym, 0);
}

static struct lin eval(struct loop *l, struct ir_node *ir, struct lin *env, bool *set)
{
    if (ir->type != IR_BIN)
        return eval_leaf(l, ir, env, set);

    struct ir_bin *bin = ir->ir;
    struct lin     a   = eval_leaf(l, bin->lhs, env, set);
    struct lin     b   = eval_leaf(l, bin->rhs, env, set);
    int32_t        k   = 0;

    switch (bin->op) {
    case TOK_PLUS:
        return lin_add(a, b, 1);
    case TOK_MINUS:
        return lin_add(a, b, (uint32_t) -1);
    case TOK_STAR:
        if (a.ok && lin_is_const(&a))
            return lin_scale(b, a.c0);
        if (b.ok && lin_is_const(&b))
            return lin_scale(a, b.c0);
        return lin_opaque();
    case TOK_SHL:
        if (int_imm(bin->rhs, &k) && k >= 0 && k <= 31)
            return lin_scale(a, (uint32_t) 1 << k);
        return lin_opaque();
    default:
        return lin_opaque();
    }
}

/* The body is straight line code of stores to scalar variables.
   Compute the value of each such variable at the end of an iteration
   in terms of values at its beginning. */
static bool loop_body(struct loop *l)
{
    struct lin env[LOOP_MAX_VARS];
    bool       set[LOOP_MAX_VARS] = {0};

    l->vars_count = 0;
    l->body_stmts = 0;

    for (struct ir_node *it = l->body; it != l->latch; it = it->next) {
        if (it->type == IR_ALLOCA)
            continue;

        if (it->type != IR_STORE)
            return 0;

        struct ir_store *store = it->ir;
        struct ir_node  *body  = store->body;

        if (!scalar_sym(store->idx))
            return 0;

        if (body->type == IR_BIN) {
            struct ir_bin *bin = body->ir;

            if (!leaf(bin->lhs) || !leaf(bin->rhs))
                return 0;
        } else if (!leaf(body)) {
            return 0;
        }

        uint64_t sym = ((struct ir_sym *) store->idx->ir)->idx;

        if (!loop_writes(l, sym, NULL)) {
            if (l->vars_count == LOOP_MAX_VARS)
                return 0;
            l->vars[l->vars_count++] = sym;
        }

        ++l->body_stmts;
    }

    /* Header temporary is written by the loop too. */
    if (l->cmp) {
        uint64_t sym = ((struct ir_sym *) ((struct ir_store *) l->cmp->ir)->idx->ir)->idx;

        if (loop_writes(l, sym, NULL))
            return 0;
    }

    for (struct ir_node *it = l->body; it != l->latch; it = it->next) {
        uint64_t pos = 0;

        if (it->type == IR_ALLOCA)
            continue;

        struct ir_store *store = it->ir;

        loop_writes(l, ((struct ir_sym *) store->idx->ir)->idx, &pos);

        env[pos] = eval(l, store->body, env, set);
        set[pos] = 1;
    }

    for (uint64_t k = 0; k < l->vars_count; ++k)
        l->vals[k] = env[k];

    return l->body_stmts > 0;
}

/* The counter is the variable of the condition changed by the loop,
   by a positive constant on each iteration. */
static bool loop_counter(struct loop *l, int32_t *step)
{
    struct ir_bin  *cmp = l->cmp
        ? ((struct ir_store *) l->cmp->ir)->body->ir
        : ((struct ir_cond  *) l->cond->ir)->cond->ir;
    struct ir_node *i   = NULL;
    uint64_t        pos = 0;

    switch (cmp->op) {
    case TOK_LT: i = cmp->lhs; l->n = cmp->rhs; l->inclusive = 0; break;
    case TOK_LE: i = cmp->lhs; l->n = cmp->rhs; l->inclusive = 1; break;
    case TOK_GT: i = cmp->rhs; l->n = cmp->lhs; l->inclusive = 0; break;
    case TOK_GE: i = cmp->rhs; l->n = cmp->lhs; l->inclusive = 1; break;
    default:     return 0;
    }

    if (i->type != IR_SYM)
        return 0;

    l->i = ((struct ir_sym *) i->ir)->idx;

    if (!loop_writes(l, l->i, &pos))
        return 0;

    /* The bound does not change. */
    if (l->n->type == IR_SYM && loop_writes(l, ((struct ir_sym *) l->n->ir)->idx, NULL))
        return 0;

    /* i = i + step */
    struct lin *v     = &l->vals[pos];
    struct atom start = { .sym = l->i, .start = 1 };

    if (!v->ok || v->n == 0)
        return 0;

    for (int k = 0; k < v->n; ++k) {
        bool self = atom_eq(v->atom[k], start);

        if ((self && v->c[k] != 1) || (!self && v->c[k] != 0))
            return 0;
    }

    if (lin_coef(v, start) != 1)
        return 0;

    *step = (int32_t) v->c0;
    return *step > 0;
}

/* Constant value `sym` has when control reaches the loop, if the
   straight line code in front of the loop sets it. */
static bool value_before(struct loop *l, uint64_t sym, int32_t *value)
{
    struct ir_node *it = l->header->prev;

    while (it && it->type == IR_PHI)
        it = it->prev;

    while (it) {
        switch (it->type) {
        case IR_JUMP:
        case IR_COND:
        case IR_RET:
            return 0;
        case IR_STORE: {
            struct ir_store *store = it->ir;
            struct ir_sym   *dst   = store->idx->ir;

            if (!dst->deref && dst->idx == sym)
                return int_imm(store->body, value);
            break;
        }
        default:
            break;
        }

        /* Beginning of a basic block: control may come from
           elsewhere than the previous statement. */
        if (it->cfg.preds.count != 1 || vector_at(it->cfg.preds, 0) != it->prev)
            return 0;

        it = it->prev;
    }

    return 0;
}

static bool leaf_value(struct loop *l, struct ir_node *ir, int32_t *value)
{
    if (int_imm(ir, value))
        return 1;

    return value_before(l, ((struct ir_sym *) ir->ir)->idx, value);
}

/* Number of iterations, when constant. */
static bool loop_trip_count(struct loop *l, int32_t step, int64_t *count)
{
    int32_t init  = 0;
    int32_t bound = 0;

    if (!value_before(l, l->i, &init) || !leaf_value(l, l->n, &bound))
        return 0;

    /* The counter must not wrap around before the end. */
    if ((int64_t) bound + step > INT32_MAX)
        return 0;

    int64_t span = (int64_t) bound - init + (l->inclusive ? 1 : 0);

    *count = span <= 0 ? 0 : (span + step - 1) / step;
    return 1;
}

/* Is `sym` read anywhere outside of the loop? */
static bool used_outside(struct ir_fn_decl *decl, struct loop *l, uint64_t sym);

/**********************************************
 **            IR construction               **
 **********************************************/
static uint64_t sym_max;

static void sym_max_collect(struct ir_fn_decl *decl)
{
    sym_max = 0;

    for (struct ir_node *it = decl->args; it; it = it->next)
        if (it->type == IR_ALLOCA && ((struct ir_alloca *) it->ir)->idx > sym_max)
            sym_max = ((struct ir_alloca *) it->ir)->idx;

    for (struct ir_node *it = decl->body; it; it = it->next) {
        uint64_t idx = 0;

        if (it->type == IR_ALLOCA)
            idx = ((struct ir_alloca *) it->ir)->idx;
        else if (it->type == IR_ALLOCA_ARRAY)
            idx = ((struct ir_alloca_array *) it->ir)->idx;
        else
            continue;

        if (idx > sym_max)
            sym_max = idx;
    }
}

static void insert_before(struct ir_fn_decl *decl, struct ir_node *pos, struct ir_node *ir)
{
    ir->next = pos;
    ir->prev = pos->prev;

    if (pos->prev)
        pos->prev->next = ir;
    else
        decl->body = ir;

    pos->prev = ir;
}

static struct ir_node *int_sym(uint64_t idx)
{
    struct ir_node *node = ir_sym_init(idx);
    struct ir_sym  *sym  = node->ir;

    sym->type_info.dt    = D_T_INT;
    sym->type_info.bytes = ir_type_size(D_T_INT);

    return node;
}

static struct ir_node *int_imm_node(uint32_t value)
{
    struct ir_node *node = ir_imm_int_init((int32_t) value);
    struct ir_imm  *imm  = node->ir;

    imm->type_info.dt    = D_T_INT;
    imm->type_info.bytes = ir_type_size(D_T_INT);

    return node;
}

/* Operand of generated code: immediate or variable. */
struct operand {
    bool     imm;
    uint32_t value;
    uint64_t sym;
};

static struct operand op_imm(uint32_t v)  { return (struct operand) { .imm = 1, .value = v }; }
static struct operand op_sym(uint64_t s)  { return (struct operand) { .imm = 0, .sym   = s }; }

static struct ir_node *op_node(struct operand o)
{
    return o.imm ? int_imm_node(o.value) : int_sym(o.sym);
}

struct emitter {
    struct ir_fn_decl *decl;
    /* Code is put in front of it. */
    struct ir_node    *pos;
    /* First emitted statement. */
    struct ir_node    *first;
};

static void emit_store(struct emitter *e, uint64_t dst, struct ir_node *body)
{
    struct ir_node *store = ir_store_init(int_sym(dst), body);

    /* Same place in the program as the code it replaces. */
    memcpy(&store->meta, &e->pos->meta, sizeof (store->meta));

    insert_before(e->decl, e->pos, store);

    if (!e->first)
        e->first = store;
}

/* New variable holding `l op r`. */
static struct operand emit_bin(
    struct emitter *e,
    enum token_type op,
    struct operand  l,
    struct operand  r
) {
    uint64_t        idx    = ++sym_max;
    struct ir_node *alloca = ir_alloca_init(D_T_INT, 0, idx);

    alloca->meta.block_depth = 0;

    /* Declarations go to the beginning of the function. */
    insert_before(e->decl, e->decl->body, alloca);

    emit_store(e, idx, ir_bin_init(op, op_node(l), op_node(r)));

    return op_sym(idx);
}

static struct operand emit_add(struct emitter *e, struct operand l, struct operand r)
{
    if (l.imm && r.imm) return op_imm(l.value + r.value);
    if (l.imm && l.value == 0) return r;
    if (r.imm && r.value == 0) return l;
    return emit_bin(e, TOK_PLUS, l, r);
}

static struct operand emit_mul(struct emitter *e, struct operand l, struct operand r)
{
    if (l.imm && r.imm) return op_imm(l.value * r.value);
    if ((l.imm && l.value == 0) || (r.imm && r.value == 0)) return op_imm(0);
    if (l.imm && l.value == 1) return r;
    if (r.imm && r.value == 1) return l;
    return emit_bin(e, TOK_STAR, l, r);
}

/* Value of an expression over invariants and the constant. */
static struct operand emit_lin(struct emitter *e, struct lin *l)
{
    struct operand acc = op_imm(l->c0);

    for (int k = 0; k < l->n; ++k) {
        if (l->c[k] == 0)
            continue;

        assert(!l->atom[k].start);

        acc = emit_add(e, acc, emit_mul(e, op_imm(l->c[k]), op_sym(l->atom[k].sym)));
    }

    return acc;
}

/**********************************************
 **             Closed form                  **
 **********************************************/
/* For each variable v written by the body, the value at the end of
   an iteration must be either

     - v + D + c * i, where D does not depend on variables changed by
       the loop and c is a constant (a sum), or
     - anything, if the value at the beginning of an iteration is not
       read by the loop, and the variable is not read after it (a
       temporary). */
static bool closed_form_possible(struct ir_fn_decl *decl, struct loop *l)
{
    struct atom i_start = { .sym = l->i, .start = 1 };

    for (uint64_t k = 0; k < l->vars_count; ++k) {
        struct atom self = { .sym = l->vars[k], .start = 1 };
        bool        read = 0;

        /* Is the value from the previous iteration read? */
        for (uint64_t j = 0; j < l->vars_count; ++j) {
            if (!l->vals[j].ok || lin_coef(&l->vals[j], self) != 0)
                read = 1;
        }

        if (l->vars[k] == l->i)
            continue;

        if (!read) {
            if (used_outside(decl, l, l->vars[k]))
                return 0;
            continue;
        }

        struct lin *v = &l->vals[k];

        if (!v->ok || lin_coef(v, self) != 1)
            return 0;

        for (int t = 0; t < v->n; ++t) {
            if (v->c[t] == 0 || !v->atom[t].start)
                continue;

            if (!atom_eq(v->atom[t], self) && !atom_eq(v->atom[t], i_start))
                return 0;
        }
    }

    /* The condition temporary keeps the value of the first check
       instead of the last one. */
    if (l->cmp) {
        uint64_t sym = ((struct ir_sym *) ((struct ir_store *) l->cmp->ir)->idx->ir)->idx;

        if (used_outside(decl, l, sym))
            return 0;
    }

    return 1;
}

/* M * (M - 1) / 2 modulo 2^32, for M > 0. Halving goes first, so
   nothing is lost on overflow:

       (M >> 1) * (M - 1) + (M & 1) * ((M - 1) >> 1) */
static struct operand emit_triangle(struct emitter *e, struct operand m)
{
    if (m.imm) {
        uint64_t v = m.value;
        return op_imm((uint32_t) (v * (v - 1) / 2));
    }

    struct operand m1   = emit_bin(e, TOK_MINUS,   m,  op_imm(1));
    struct operand half = emit_bin(e, TOK_SHR,     m,  op_imm(1));
    struct operand even = emit_mul(e, half, m1);
    struct operand odd  = emit_bin(e, TOK_BIT_AND, m,  op_imm(1));
    struct operand h1   = emit_bin(e, TOK_SHR,     m1, op_imm(1));
    struct operand rest = emit_mul(e, odd, h1);

    return emit_add(e, even, rest);
}

static void closed_form(struct ir_fn_decl *decl, struct loop *l, int32_t step, bool constant, int64_t count)
{
    struct emitter e     = { .decl = decl, .pos = l->body };
    struct atom    i_s   = { .sym = l->i, .start = 1 };
    struct operand m     = {0};
    struct operand tri   = {0};
    bool           tri_ok = 0;

    /* Executed only if the first check of the condition holds, then
       the number of iterations is n - i (step is 1 here, unless the
       count is constant). */
    if (constant) {
        m = op_imm((uint32_t) count);
    } else {
        struct operand n = l->n->type == IR_IMM
            ? op_imm((uint32_t) ((struct ir_imm *) l->n->ir)->imm.__int)
            : op_sym(((struct ir_sym *) l->n->ir)->idx);

        m = emit_bin(&e, TOK_MINUS, n, op_sym(l->i));
    }

    for (uint64_t k = 0; k < l->vars_count; ++k) {
        struct atom self = { .sym = l->vars[k], .start = 1 };
        struct lin  d    = l->vals[k];
        uint32_t    ci   = 0;
        bool        sum  = 0;

        if (l->vars[k] == l->i || !d.ok)
            continue;

        /* Sums only, temporaries are dropped. */
        for (uint64_t j = 0; j < l->vars_count; ++j)
            if (!l->vals[j].ok || lin_coef(&l->vals[j], self) != 0)
                sum = 1;

        if (!sum)
            continue;

        /* d = D + ci * i */
        ci = lin_coef(&d, i_s);

        for (int t = 0; t < d.n; ++t)
            if (d.atom[t].start)
                d.c[t] = 0;

        /* v += D * M + ci * (i * M + step * M * (M - 1) / 2) */
        struct operand inc = emit_mul(&e, emit_lin(&e, &d), m);

        if (ci != 0) {
            if (!tri_ok) {
                tri    = emit_triangle(&e, m);
                tri_ok = 1;
            }

            struct operand first = emit_mul(&e, op_sym(l->i), m);
            struct operand rest  = emit_mul(&e, op_imm((uint32_t) step), tri);
            struct operand sum_i = emit_add(&e, first, rest);

            inc = emit_add(&e, inc, emit_mul(&e, op_imm(ci), sum_i));
        }

        if (!inc.imm || inc.value != 0)
            emit_store(&e, l->vars[k], ir_bin_init(TOK_PLUS, int_sym(l->vars[k]), op_node(inc)));
    }

    /* The counter last, the sums above use its initial value. */
    struct operand advance = emit_mul(&e, m, op_imm((uint32_t) step));
    emit_store(&e, l->i, ir_bin_init(TOK_PLUS, int_sym(l->i), op_node(advance)));

    /* The body runs once now and falls through to the exit. */
    {
        struct ir_node *it = l->body;

        while (it != l->latch) {
            struct ir_node *next = it->next;

            if (it->type != IR_ALLOCA)
                ir_stmt_remove(decl, it);

            it = next;
        }

        ir_stmt_remove(decl, l->latch);
    }

    struct ir_cond *cond = l->cond->ir;
    cond->target     = e.first;
    cond->goto_label = e.first->instr_idx;
}

/**********************************************
 **               Unrolling                  **
 **********************************************/
static struct ir_node *copy_expr(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM: {
        struct ir_imm *imm = ir->ir;
        return int_imm_node((uint32_t) imm->imm.__int);
    }
    case IR_SYM:
        return int_sym(((struct ir_sym *) ir->ir)->idx);
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        return ir_bin_init(bin->op, copy_expr(bin->lhs), copy_expr(bin->rhs));
    }
    default:
        assert(0 && "Unexpected expression in a scalar loop");
        return NULL;
    }
}

static void unroll(struct ir_fn_decl *decl, struct loop *l, int64_t count)
{
    ir_vector_t region = {0};

    for (struct ir_node *it = l->header; it != l->latch->next; it = it->next)
        vector_push_back(region, it);

    /* Copies replace the whole loop, the condition included. */
    for (int64_t k = 0; k < count; ++k) {
        for (struct ir_node *it = l->body; it != l->latch; it = it->next) {
            if (it->type != IR_STORE)
                continue;

            struct ir_store *store = it->ir;
            struct ir_node  *copy  = ir_store_init(
                int_sym(((struct ir_sym *) store->idx->ir)->idx),
                copy_expr(store->body)
            );

            /* Not inside of the loop any more. */
            memcpy(&copy->meta, &l->header->meta, sizeof (copy->meta));

            insert_before(decl, l->after, copy);
        }
    }

    /* Declarations stay, phi nodes are dropped by SSA rebuild. */
    vector_foreach(region, k) {
        struct ir_node *it = vector_at(region, k);

        if (it->type != IR_ALLOCA && it->type != IR_PHI)
            ir_stmt_remove(decl, it);
    }

    vector_free(region);
}

/**********************************************
 **                 Driver                   **
 **********************************************/
static bool expr_reads(struct ir_node *ir, uint64_t sym)
{
    if (!ir)
        return 0;

    switch (ir->type) {
    case IR_SYM:
        return ((struct ir_sym *) ir->ir)->idx == sym;
    case IR_BIN:
        return expr_reads(((struct ir_bin *) ir->ir)->lhs, sym) ||
               expr_reads(((struct ir_bin *) ir->ir)->rhs, sym);
    case IR_FN_CALL:
        for (struct ir_node *a = ((struct ir_fn_call *) ir->ir)->args; a; a = a->next)
            if (expr_reads(a, sym))
                return 1;
        return 0;
    default:
        return 0;
    }
}

static bool used_outside(struct ir_fn_decl *decl, struct loop *l, uint64_t sym)
{
    bool inside = 0;

    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it == l->header)
            inside = 1;

        if (!inside) {
            switch (it->type) {
            case IR_STORE: {
                struct ir_store *store = it->ir;
                struct ir_sym   *dst   = store->idx->ir;

                if (expr_reads(store->body, sym) || (dst->deref && dst->idx == sym))
                    return 1;
                break;
            }
            case IR_COND:
                if (expr_reads(((struct ir_cond *) it->ir)->cond, sym))
                    return 1;
                break;
            case IR_RET:
                if (expr_reads(((struct ir_ret *) it->ir)->body, sym))
                    return 1;
                break;
            case IR_FN_CALL:
                if (expr_reads(it, sym))
                    return 1;
                break;
            default:
                break;
            }
        }

        if (it == l->latch)
            inside = 0;
    }

    return 0;
}

static bool loop_try(struct ir_fn_decl *decl, struct ir_node *latch)
{
    struct loop l     = { .latch = latch };
    int32_t     step  = 0;
    int64_t     count = 0;
    bool        constant = 0;

    l.header = ((struct ir_jump *) latch->ir)->target;

    if (!l.header || !ir_dominates(l.header, latch))
        return 0;

    if (!loop_header(&l) || !loop_entries(decl, &l) || !loop_body(&l))
        return 0;

    if (!loop_counter(&l, &step))
        return 0;

    constant = loop_trip_count(&l, step, &count);

    /* Unknown bound: n - i iterations only for `i < n` by one. */
    if (closed_form_possible(decl, &l) && (constant || (step == 1 && !l.inclusive))) {
        closed_form(decl, &l, step, constant, count);
        return 1;
    }

    /* The condition temporary is not computed by the copies. */
    if (l.cmp && used_outside(decl, &l, ((struct ir_sym *) ((struct ir_store *) l.cmp->ir)->idx->ir)->idx))
        return 0;

    if (constant && count * (int64_t) l.body_stmts <= UNROLL_MAX_STMTS) {
        unroll(decl, &l, count);
        return 1;
    }

    return 0;
}

static bool ssa_computed(struct ir_fn_decl *decl)
{
    for (struct ir_node *it = decl->body; it; it = it->next)
        if (it->type == IR_PHI)
            return 1;

    return 0;
}

static bool ir_opt_unroll_fn_decl(struct ir_fn_decl *decl)
{
    if (!ssa_computed(decl))
        return 0;

    scalars_collect(decl);
    sym_max_collect(decl);

    /* One loop at a time: CFG and dominators are stale afterwards. */
    for (struct ir_node *it = decl->body; it; it = it->next)
        if (it->type == IR_JUMP && loop_try(decl, it))
            return 1;

    return 0;
}

void ir_opt_unroll(struct ir_unit *ir)
{
    /* Loops are transformed one by one, innermost first (an outer
       loop is not scalar while it contains another one). */
    for (int round = 0; round < 64; ++round) {
        bool changed = 0;

        for (struct ir_node *it = ir->fn_decls; it; it = it->next)
            changed |= ir_opt_unroll_fn_decl(it->ir);

        if (!changed)
            break;

        ir_ssa_rebuild(ir);
    }

    hashmap_destroy(&scalars);
}
