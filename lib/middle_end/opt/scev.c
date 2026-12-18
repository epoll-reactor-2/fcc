/* scev.c - Scalar evolution of counted loops.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* Scalar evolution describes how integer variables change from one
   iteration of a loop to the next one. It does not change the IR,
   transformations (closed form, unrolling) are built on top of it.

   Only scalar `int` variables, whose address is never taken, are
   analyzed. Each of them gets a value at the end of an iteration,
   which is a linear expression over

     - variables not changed by the loop (invariants), and
     - values variables changed by the loop had at the beginning
       of the iteration.

   Branches inside of the body are allowed, if their conditions are
   known once the counter modulo some period is known:

       for (int i = 0; i < n; ++i) {
           if (i % 2 == 0)
               r += i;
           else
               r -= i;
       }

   The body is then executed symbolically once per residue of the
   counter, each time along a single path:

       i ≡ 0 (mod 2):   r = r + i
       i ≡ 1 (mod 2):   r = r - i

   The period is found on the way: execution starts with period 1 and
   is restarted with a larger one whenever an expression like `i % p`
   or `i & m` needs it.

   C remainder of a negative number is not negative. `i % p` is
   therefore only periodic while the counter is not negative, unless
   it is only compared against zero. Such assumption is recorded, it
   is up to the user of the analysis to prove it.

   Semantics are those of the back ends: one storage slot per symbol,
   32-bit two's complement arithmetic. */

#include "middle_end/opt/scev.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/dom.h"
#include "middle_end/ir/ir.h"
#include "util/alloc.h"
#include "util/hashmap.h"
#include "util/vector.h"
#include <string.h>

/**********************************************
 **            Linear expressions            **
 **********************************************/
static struct scev_linear lin_const(uint32_t c)
{
    struct scev_linear l = {
        .ok = 1,
        .c0 = c
    };
    return l;
}

static struct scev_linear lin_opaque()
{
    struct scev_linear l = { .ok = 0 };
    return l;
}

bool scev_atom_eq(struct scev_atom a, struct scev_atom b)
{
    return a.sym == b.sym && a.start == b.start && a.pw == b.pw;
}

static void lin_add_term(struct scev_linear *l, struct scev_atom a, uint32_t c)
{
    for (int i = 0; i < l->n; ++i) {
        if (scev_atom_eq(l->atom[i], a)) {
            l->c[i] += c;
            return;
        }
    }

    if (l->n == SCEV_MAX_TERMS) {
        l->ok = 0;
        return;
    }

    l->atom[l->n] = a;
    l->c[l->n]    = c;
    ++l->n;
}

static struct scev_linear lin_atom(uint64_t sym, bool start)
{
    struct scev_linear l = lin_const(0);
    struct scev_atom   a = { .sym = sym, .start = start };

    lin_add_term(&l, a, 1);
    return l;
}

/* l + k * r */
static struct scev_linear lin_add(struct scev_linear l, struct scev_linear r, uint32_t k)
{
    if (!l.ok || !r.ok) {
        return lin_opaque();
    }

    l.c0 += k * r.c0;

    for (int i = 0; i < r.n; ++i) {
        lin_add_term(&l, r.atom[i], k * r.c[i]);
    }

    return l;
}

static struct scev_linear lin_scale(struct scev_linear l, uint32_t k)
{
    return lin_add(lin_const(0), l, k);
}

/* a * b, where both are polynomials in the counter at the beginning
   of the iteration (atoms `counter`^(pw + 1)) and constants. Anything
   else multiplied by a non-constant is opaque. */
static struct scev_linear lin_mul_poly(uint64_t counter, struct scev_linear a, struct scev_linear b)
{
    struct scev_linear r = lin_const(a.c0 * b.c0);

    if (!a.ok || !b.ok) {
        return lin_opaque();
    }

    for (int t = 0; t < a.n; ++t) {
        lin_add_term(&r, a.atom[t], a.c[t] * b.c0);
    }

    for (int u = 0; u < b.n; ++u) {
        lin_add_term(&r, b.atom[u], b.c[u] * a.c0);
    }

    for (int t = 0; t < a.n; ++t) {
        for (int u = 0; u < b.n; ++u) {
            struct scev_atom x = a.atom[t];
            struct scev_atom y = b.atom[u];

            if (a.c[t] == 0 || b.c[u] == 0) {
                continue;
            }

            if (!x.start || !y.start || x.sym != counter || y.sym != counter) {
                return lin_opaque();
            }

            /* i^(x.pw + 1) * i^(y.pw + 1) = i^(x.pw + y.pw + 2) */
            if (x.pw + y.pw + 2 > SCEV_MAX_POW) {
                return lin_opaque();
            }

            struct scev_atom p = { .sym = counter, .start = 1, .pw = (uint8_t) (x.pw + y.pw + 1) };

            lin_add_term(&r, p, a.c[t] * b.c[u]);
        }
    }

    return r.ok ? r : lin_opaque();
}

static bool lin_is_poly(const struct scev_linear *l)
{
    for (int i = 0; i < l->n; ++i) {
        if (l->c[i] != 0 && l->atom[i].pw != 0) {
            return 1;
        }
    }
    return 0;
}

static bool lin_is_const(const struct scev_linear *l)
{
    if (!l->ok) {
        return 0;
    }

    for (int i = 0; i < l->n; ++i) {
        if (l->c[i] != 0) {
            return 0;
        }
    }

    return 1;
}

uint32_t scev_linear_coef(const struct scev_linear *l, struct scev_atom a)
{
    for (int i = 0; i < l->n; ++i) {
        if (scev_atom_eq(l->atom[i], a)) {
            return l->c[i];
        }
    }

    return 0;
}

bool scev_linear_eq(const struct scev_linear *a, const struct scev_linear *b)
{
    if (!a->ok || !b->ok || a->c0 != b->c0) {
        return 0;
    }

    for (int i = 0; i < a->n; ++i) {
        if (scev_linear_coef(b, a->atom[i]) != a->c[i]) {
            return 0;
        }
    }

    for (int i = 0; i < b->n; ++i) {
        if (scev_linear_coef(a, b->atom[i]) != b->c[i]) {
            return 0;
        }
    }

    return 1;
}

bool scev_compute_int(int op, int32_t l, int32_t r, int32_t *out)
{
    uint32_t ul = (uint32_t) l;
    uint32_t ur = (uint32_t) r;

    switch (op) {
    case TOK_AND:     *out = l && r; return 1;
    case TOK_OR:      *out = l || r; return 1;
    case TOK_XOR:     *out = (int32_t) (ul ^ ur); return 1;
    case TOK_BIT_AND: *out = (int32_t) (ul & ur); return 1;
    case TOK_BIT_OR:  *out = (int32_t) (ul | ur); return 1;
    case TOK_EQ:      *out = l == r; return 1;
    case TOK_NEQ:     *out = l != r; return 1;
    case TOK_GT:      *out = l  > r; return 1;
    case TOK_LT:      *out = l  < r; return 1;
    case TOK_GE:      *out = l >= r; return 1;
    case TOK_LE:      *out = l <= r; return 1;
    case TOK_PLUS:    *out = (int32_t) (ul + ur); return 1;
    case TOK_MINUS:   *out = (int32_t) (ul - ur); return 1;
    case TOK_STAR:    *out = (int32_t) (ul * ur); return 1;
    case TOK_SHL:
    case TOK_SHR:
        if (r < 0 || r > 31) {
            return 0;
        }
        /* Arithmetic shift, as the target does. */
        *out = op == TOK_SHL ? (int32_t) (ul << r) : l >> r;
        return 1;
    case TOK_SLASH:
    case TOK_MOD:
        if (r == 0 || (l == INT32_MIN && r == -1)) {
            return 0;
        }
        *out = op == TOK_SLASH ? l / r : l % r;
        return 1;
    default:
        return 0;
    }
}

/**********************************************
 **             Scalar variables             **
 **********************************************/
/* Key:   symbol index of a scalar `int` or `float` variable whose
          value is changed only by stores to it.
   Value: its type. Scalar evolution is about `int` ones only. */
static hashmap_t scalars;

static void scalars_add(struct ir_node *ir)
{
    if (ir->type != IR_ALLOCA) {
        return;
    }

    struct ir_alloca *alloca = ir->ir;

    if ((alloca->dt == D_T_INT || alloca->dt == D_T_FLOAT) && alloca->ptr_depth == 0) {
        hashmap_put(&scalars, alloca->idx, alloca->dt);
    }
}

/* Drop from scalars if '*sym' or '&sym'. */
static void scalars_drop_expr(struct ir_node *ir)
{
    if (!ir) {
        return;
    }

    switch (ir->type) {
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;
        if (sym->deref || sym->addr_of) {
            hashmap_remove(&scalars, sym->idx);
        }
        break;
    }
    case IR_BIN:
        scalars_drop_expr(((struct ir_bin *) ir->ir)->lhs);
        scalars_drop_expr(((struct ir_bin *) ir->ir)->rhs);
        break;
    case IR_FN_CALL:
        for (struct ir_node *a = ((struct ir_fn_call *) ir->ir)->args; a; a = a->next) {
            scalars_drop_expr(a);
        }
        break;
    default:
        break;
    }
}

void scev_fn_begin(struct ir_fn_decl *decl)
{
    hashmap_reset(&scalars, 128);

    for (struct ir_node *it = decl->args; it; it = it->next) {
        scalars_add(it);
    }

    for (struct ir_node *it = decl->body; it; it = it->next) {
        scalars_add(it);
    }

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

void scev_cleanup()
{
    hashmap_destroy(&scalars);
}

bool scev_scalar_type(uint64_t sym, enum data_type *dt)
{
    bool     ok  = 0;
    uint64_t got = hashmap_get(&scalars, sym, &ok);

    if (ok) {
        *dt = (enum data_type) got;
    }

    return ok;
}

static bool scalar_sym(struct ir_node *ir)
{
    enum data_type dt = D_T_UNKNOWN;

    if (!ir || ir->type != IR_SYM) {
        return 0;
    }
    struct ir_sym *sym = ir->ir;
    return !sym->deref && !sym->addr_of && scev_scalar_type(sym->idx, &dt) && dt == D_T_INT;
}

static bool int_imm(struct ir_node *ir, int32_t *value)
{
    if (!ir || ir->type != IR_IMM) {
        return 0;
    }
    struct ir_imm *imm = ir->ir;
    if (imm->type != IMM_INT) {
        return 0;
    }
    *value = imm->imm.__int;
    return 1;
}

static bool leaf(struct ir_node *ir)
{
    int32_t v = 0;
    return int_imm(ir, &v) || scalar_sym(ir);
}

/* Leaf, or binary operation of leaves. */
static bool expr_simple(struct ir_node *ir)
{
    if (ir->type == IR_BIN) {
        struct ir_bin *bin = ir->ir;
        return leaf(bin->lhs) && leaf(bin->rhs);
    }

    return leaf(ir);
}

/* Division by zero must still happen at run time. */
static bool expr_traps(struct ir_node *ir)
{
    if (ir->type != IR_BIN) {
        return 0;
    }

    struct ir_bin *bin = ir->ir;
    int32_t        r   = 0;

    if (bin->op != TOK_SLASH && bin->op != TOK_MOD) {
        return 0;
    }

    return !int_imm(bin->rhs, &r) || r == 0 || r == -1;
}

/**********************************************
 **               Loop shape                 **
 **********************************************/
static struct ir_node *real_next(struct ir_node *ir)
{
    struct ir_node *it = ir->next;

    while (it && it->type == IR_PHI) {
        it = it->next;
    }
    return it;
}

static bool scev_loop_writes(struct scev_loop *l, uint64_t sym, uint64_t *pos)
{
    for (uint64_t k = 0; k < l->vars_count; ++k) {
        if (l->vars[k] == sym) {
            if (pos) {
                *pos = k;
            }
            return 1;
        }
    }

    return 0;
}

bool scev_loop_cmp_sym(struct scev_loop *l, uint64_t *sym)
{
    if (!l->cmp) {
        return 0;
    }

    *sym = ((struct ir_sym *) ((struct ir_store *) l->cmp->ir)->idx->ir)->idx;
    return 1;
}

static struct ir_bin *loop_cmp(struct scev_loop *l)
{
    return l->cmp
        ? ((struct ir_store *) l->cmp->ir)->body->ir
        : ((struct ir_cond  *) l->cond->ir)->cond->ir;
}

/* Header: [t = X op Y], if t != 0 / if X op Y, jmp E. */
static bool loop_header(struct scev_loop *l)
{
    struct ir_node *it  = l->header;
    struct ir_bin  *cmp = NULL;

    /* Declarations do nothing (they are left in place). */
    while (it && it->type == IR_ALLOCA) {
        it = it->next;
    }

    if (!it) {
        return 0;
    }

    if (it->type == IR_STORE && it->next && it->next->type == IR_COND) {
        struct ir_store *store = it->ir;
        struct ir_cond  *cond  = it->next->ir;
        struct ir_bin   *test  = cond->cond->ir;
        int32_t          zero  = 1;

        if (!scalar_sym(store->idx) || store->body->type != IR_BIN) {
            return 0;
        }

        if (test->op != TOK_NEQ ||
            !int_imm(test->rhs, &zero) || zero != 0 ||
            test->lhs->type != IR_SYM ||
            ((struct ir_sym *) test->lhs->ir)->idx != ((struct ir_sym *) store->idx->ir)->idx) {
            return 0;
        }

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

    if (!l->exit || l->exit->type != IR_JUMP) {
        return 0;
    }

    l->body  = l->exit->next;
    l->after = real_next(l->latch);

    if (((struct ir_cond *) l->cond->ir)->target != l->body ||
        ((struct ir_jump *) l->exit->ir)->target != l->after ||
        !l->after) {
        return 0;
    }

    /* Normalize to `i < n` or `i <= n`. The roles of operands are
       known once the body is analyzed, see loop_counter(). */
    switch (cmp->op) {
    case TOK_LT:
    case TOK_LE:
    case TOK_GT:
    case TOK_GE:
        break;
    default:
        return 0;
    }

    return leaf(cmp->lhs) && leaf(cmp->rhs);
}

/* Control enters the loop only through the condition and comes back
   only through the back edge. Branches inside of the body are checked
   by loop_body_scan(). */
static bool loop_entries(struct ir_fn_decl *decl, struct scev_loop *l)
{
    hashmap_t inside = {0};
    bool      ok     = 1;

    hashmap_init(&inside, 64);

    for (struct ir_node *it = l->header; it != l->latch->next; it = it->next) {
        hashmap_put(&inside, (uint64_t) it, 1);
    }

    for (struct ir_node *it = decl->body; it && ok; it = it->next) {
        struct ir_node *target = NULL;

        if (it->type == IR_JUMP) {
            target = ((struct ir_jump *) it->ir)->target;
        } else if (it->type == IR_COND) {
            target = ((struct ir_cond *) it->ir)->target;
        } else {
            continue;
        }

        if (!hashmap_has(&inside, (uint64_t) target)) {
            continue;
        }

        ok = (it == l->latch && target == l->header) ||
             (it == l->cond  && target == l->body)   ||
             (it != l->latch && it != l->cond &&
              hashmap_has(&inside, (uint64_t) it) && target != l->header);
    }

    hashmap_destroy(&inside);
    return ok;
}

/* Is `target` after `from`, but not after the latch? */
static bool loop_forward(struct scev_loop *l, hashmap_t *pos, struct ir_node *from, struct ir_node *target)
{
    bool     ok_from   = 0;
    bool     ok_target = 0;
    uint64_t p_from    = hashmap_get(pos, (uint64_t) from,     &ok_from);
    uint64_t p_target  = hashmap_get(pos, (uint64_t) target,   &ok_target);
    bool     ok_latch  = 0;
    uint64_t p_latch   = hashmap_get(pos, (uint64_t) l->latch, &ok_latch);

    return ok_from && ok_target && ok_latch &&
           p_target > p_from && p_target <= p_latch;
}

/* The body consists of stores to scalar variables of simple
   expressions, and forward branches inside of the body. */
static bool loop_body_scan(struct scev_loop *l)
{
    hashmap_t pos = {0};
    uint64_t  k   = 0;
    bool      ok  = 1;

    hashmap_init(&pos, 64);

    for (struct ir_node *it = l->header; it != l->latch->next; it = it->next) {
        hashmap_put(&pos, (uint64_t) it, k++);
    }

    l->straight = 1;

    for (struct ir_node *it = l->body; it != l->latch && ok; it = it->next) {
        switch (it->type) {
        case IR_ALLOCA:
        case IR_PHI:
            break;
        case IR_STORE: {
            struct ir_store *store = it->ir;

            if (!scalar_sym(store->idx) || !expr_simple(store->body)) {
                ok = 0;
                break;
            }

            if (expr_traps(store->body)) {
                l->traps = 1;
            }

            uint64_t sym = ((struct ir_sym *) store->idx->ir)->idx;

            if (!scev_loop_writes(l, sym, NULL)) {
                if (l->vars_count == SCEV_MAX_VARS) {
                    ok = 0;
                    break;
                }
                l->vars[l->vars_count++] = sym;
            }

            ++l->body_stmts;
            break;
        }
        case IR_COND: {
            struct ir_cond *cond = it->ir;

            l->straight = 0;
            ok = cond->cond->type == IR_BIN &&
                 expr_simple(cond->cond) &&
                 !expr_traps(cond->cond) &&
                 loop_forward(l, &pos, it, cond->target);
            break;
        }
        case IR_JUMP:
            l->straight = 0;
            ok = loop_forward(l, &pos, it, ((struct ir_jump *) it->ir)->target);
            break;
        default:
            ok = 0;
            break;
        }
    }

    hashmap_destroy(&pos);

    /* Header temporary is written by the loop too. */
    uint64_t cmp = 0;

    if (ok && scev_loop_cmp_sym(l, &cmp) && scev_loop_writes(l, cmp, NULL)) {
        return 0;
    }

    return ok && l->body_stmts > 0;
}

/**********************************************
 **           Symbolic execution             **
 **********************************************/
enum {
    EVAL_OK,
    /* Not periodic, or too complicated. */
    EVAL_FAIL,
    /* Needs a period, which the current one is not a multiple of. */
    EVAL_PERIOD
};

/* Value of an expression on the current path. */
struct scev_val {
    struct scev_linear lin;
    /* `i % p` of a negative counter is lin - p. It does not matter
       for the comparison with zero, any other use assumes that the
       counter is not negative. */
    bool               signdep;
};

/* Execution of the body along one path. */
struct scev_walk {
    struct scev_loop  *l;
    /* i mod period at the beginning of the iteration. */
    uint32_t           rho;
    struct scev_linear env[SCEV_MAX_VARS];
    bool               set[SCEV_MAX_VARS];
    bool               signdep[SCEV_MAX_VARS];
    /* Period required by the expression which returned EVAL_PERIOD. */
    uint32_t           need;
};

static struct scev_val val_of(struct scev_linear lin)
{
    struct scev_val v = { .lin = lin };
    return v;
}

static struct scev_val walk_leaf(struct scev_walk *w, struct ir_node *ir)
{
    int32_t  v   = 0;
    uint64_t pos = 0;

    if (int_imm(ir, &v)) {
        return val_of(lin_const((uint32_t) v));
    }

    uint64_t sym = ((struct ir_sym *) ir->ir)->idx;

    if (scev_loop_writes(w->l, sym, &pos)) {
        if (w->set[pos]) {
            struct scev_val val = val_of(w->env[pos]);
            val.signdep = w->signdep[pos];
            return val;
        }
        return val_of(lin_atom(sym, 1));
    }

    return val_of(lin_atom(sym, 0));
}

static bool val_const(struct scev_val *v, int32_t *c)
{
    if (!lin_is_const(&v->lin)) {
        return 0;
    }

    *c = (int32_t) v->lin.c0;
    return 1;
}

/* Is `v` the counter at the beginning of the iteration plus `*c`? */
static bool val_counter(struct scev_walk *w, struct scev_val *v, int32_t *c)
{
    struct scev_atom i = { .sym = w->l->i, .start = 1 };

    if (!v->lin.ok || v->signdep || scev_linear_coef(&v->lin, i) != 1) {
        return 0;
    }

    for (int k = 0; k < v->lin.n; ++k) {
        if (!scev_atom_eq(v->lin.atom[k], i) && v->lin.c[k] != 0) {
            return 0;
        }
    }

    *c = (int32_t) v->lin.c0;
    return 1;
}

/* Value used in a way which depends on its sign. */
static void val_use(struct scev_walk *w, struct scev_val *v)
{
    if (v->signdep) {
        w->l->nonneg = 1;
    }
}

/* Periodic value of the counter: i % p, i & m. */
static int walk_periodic(struct scev_walk *w, struct ir_bin *bin, struct scev_val *a, struct scev_val *b, struct scev_val *out)
{
    int32_t  c = 0;
    int32_t  k = 0;
    uint32_t p = 0;

    *out = val_of(lin_opaque());

    if (bin->op == TOK_MOD) {
        /* Wrap around of i + c breaks the period, unless it is
           a power of two. Plain counter only. */
        if (!val_counter(w, a, &c) || c != 0 || !val_const(b, &k) || k <= 0 || k > SCEV_MAX_PERIOD) {
            return EVAL_OK;
        }
        p = (uint32_t) k;
    } else {
        /* i & m depends on the bits of i below the highest bit of m,
           which are the same for i and i mod 2^bits. Wrap around
           keeps them. */
        if (val_counter(w, a, &c) && val_const(b, &k)) {
        } else if (val_counter(w, b, &c) && val_const(a, &k)) {
        } else {
            return EVAL_OK;
        }
        if (k < 0 || k >= SCEV_MAX_PERIOD) {
            return EVAL_OK;
        }
        p = 1;
        while (p <= (uint32_t) k) {
            p <<= 1;
        }
    }

    if (w->l->period % p != 0) {
        w->need = p;
        return EVAL_PERIOD;
    }

    if (bin->op == TOK_MOD) {
        uint32_t r = w->rho % p;

        *out = val_of(lin_const(r));
        out->signdep = r != 0;
    } else {
        *out = val_of(lin_const((w->rho + (uint32_t) c) & (uint32_t) k));
    }

    return EVAL_OK;
}

static int walk_eval(struct scev_walk *w, struct ir_node *ir, struct scev_val *out)
{
    if (ir->type != IR_BIN) {
        *out = walk_leaf(w, ir);
        return EVAL_OK;
    }

    struct ir_bin  *bin = ir->ir;
    struct scev_val a   = walk_leaf(w, bin->lhs);
    struct scev_val b   = walk_leaf(w, bin->rhs);
    int32_t         ca  = 0;
    int32_t         cb  = 0;
    bool            ka  = val_const(&a, &ca);
    bool            kb  = val_const(&b, &cb);
    int32_t         r   = 0;

    /* `i % p` is not zero for both signs of `i`, if it is not zero
       for one of them. */
    if ((bin->op == TOK_EQ || bin->op == TOK_NEQ) && ka && kb &&
        ((a.signdep && cb == 0) || (b.signdep && ca == 0))) {
        *out = val_of(lin_const(bin->op == TOK_NEQ));
        return EVAL_OK;
    }

    val_use(w, &a);
    val_use(w, &b);

    if (ka && kb) {
        *out = val_of(scev_compute_int(bin->op, ca, cb, &r) ? lin_const((uint32_t) r) : lin_opaque());
        return EVAL_OK;
    }

    switch (bin->op) {
    case TOK_PLUS:
        *out = val_of(lin_add(a.lin, b.lin, 1));
        return EVAL_OK;
    case TOK_MINUS:
        *out = val_of(lin_add(a.lin, b.lin, (uint32_t) -1));
        return EVAL_OK;
    case TOK_STAR:
        if (ka) {
            *out = val_of(lin_scale(b.lin, (uint32_t) ca));
        } else if (kb) {
            *out = val_of(lin_scale(a.lin, (uint32_t) cb));
        } else {
            *out = val_of(lin_mul_poly(w->l->i, a.lin, b.lin));
            if (out->lin.ok && lin_is_poly(&out->lin)) {
                w->l->poly = 1;
            }
        }
        return EVAL_OK;
    case TOK_SHL:
        if (kb && cb >= 0 && cb <= 31) {
            *out = val_of(lin_scale(a.lin, (uint32_t) 1 << cb));
        } else {
            *out = val_of(lin_opaque());
        }
        return EVAL_OK;
    case TOK_MOD:
    case TOK_BIT_AND:
        return walk_periodic(w, bin, &a, &b, out);
    default:
        *out = val_of(lin_opaque());
        return EVAL_OK;
    }
}

/* Follow the body from its beginning to the latch. Every condition
   must be known on the way. Branches only go forward, so this ends. */
static int walk(struct scev_walk *w)
{
    struct scev_loop *l  = w->l;
    struct ir_node   *it = l->body;
    struct scev_val   v  = {0};
    int32_t           c  = 0;
    int               rc = EVAL_OK;

    while (it != l->latch) {
        switch (it->type) {
        case IR_STORE: {
            struct ir_store *store = it->ir;
            uint64_t         pos   = 0;

            if ((rc = walk_eval(w, store->body, &v)) != EVAL_OK) {
                return rc;
            }

            scev_loop_writes(l, ((struct ir_sym *) store->idx->ir)->idx, &pos);
            w->env[pos]     = v.lin;
            w->signdep[pos] = v.signdep;
            w->set[pos]     = 1;
            it = it->next;
            break;
        }
        case IR_COND: {
            struct ir_cond *cond = it->ir;

            if ((rc = walk_eval(w, cond->cond, &v)) != EVAL_OK) {
                return rc;
            }
            if (!val_const(&v, &c)) {
                return EVAL_FAIL;
            }

            it = c != 0 ? cond->target : it->next;
            break;
        }
        case IR_JUMP:
            it = ((struct ir_jump *) it->ir)->target;
            break;
        default:
            it = it->next;
            break;
        }
    }

    return EVAL_OK;
}

static uint32_t gcd(uint32_t a, uint32_t b)
{
    while (b) {
        uint32_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Fill l->vals, finding the period on the way. */
static bool loop_evolve(struct scev_loop *l)
{
    struct scev_walk *w = weak_malloc(sizeof (*w));

    l->period = 1;

    for (;;) {
        bool restart = 0;

        weak_free(l->vals);
        l->vals   = weak_calloc(l->period, sizeof (*l->vals));
        l->nonneg = 0;
        l->poly   = 0;
        memset(l->vars_nonneg, 0, sizeof (l->vars_nonneg));

        for (uint32_t rho = 0; rho < l->period && !restart; ++rho) {
            memset(w, 0, sizeof (*w));
            w->l   = l;
            w->rho = rho;

            switch (walk(w)) {
            case EVAL_FAIL:
                weak_free(w);
                return 0;
            case EVAL_PERIOD: {
                uint32_t p = l->period / gcd(l->period, w->need) * w->need;

                if (p > SCEV_MAX_PERIOD) {
                    weak_free(w);
                    return 0;
                }
                l->period = p;
                restart   = 1;
                break;
            }
            default:
                break;
            }

            if (restart) {
                break;
            }

            for (uint64_t k = 0; k < l->vars_count; ++k) {
                l->vals[rho][k] = w->set[k] ? w->env[k] : lin_atom(l->vars[k], 1);

                if (w->set[k] && w->signdep[k]) {
                    l->vars_nonneg[k] = 1;
                }
            }
        }

        if (!restart) {
            weak_free(w);
            return 1;
        }
    }
}

void scev_loop_live(struct ir_fn_decl *decl, struct scev_loop *l, bool *live)
{
    bool changed = 1;

    for (uint64_t k = 0; k < l->vars_count; ++k) {
        live[k] = l->vars[k] == l->i || scev_used_outside(decl, l, l->vars[k]);
    }

    /* A value nobody knows anything about may read anything. */
    while (changed) {
        changed = 0;

        for (uint64_t j = 0; j < l->vars_count; ++j) {
            if (!live[j]) {
                continue;
            }

            for (uint32_t rho = 0; rho < l->period; ++rho) {
                struct scev_linear *v = &l->vals[rho][j];

                for (uint64_t k = 0; k < l->vars_count; ++k) {
                    struct scev_atom start = { .sym = l->vars[k], .start = 1 };

                    if (!live[k] && (!v->ok || scev_linear_coef(v, start) != 0)) {
                        live[k] = 1;
                        changed = 1;
                    }
                }
            }
        }
    }
}

/**********************************************
 **               Counter                    **
 **********************************************/
/* The counter is the variable of the condition changed by the loop.
   The bound is not changed by it. */
static bool loop_counter_find(struct scev_loop *l)
{
    struct ir_bin  *cmp = loop_cmp(l);
    struct ir_node *i   = NULL;

    switch (cmp->op) {
    case TOK_LT: i = cmp->lhs; l->n = cmp->rhs; l->inclusive = 0; break;
    case TOK_LE: i = cmp->lhs; l->n = cmp->rhs; l->inclusive = 1; break;
    case TOK_GT: i = cmp->rhs; l->n = cmp->lhs; l->inclusive = 0; break;
    case TOK_GE: i = cmp->rhs; l->n = cmp->lhs; l->inclusive = 1; break;
    default:     return 0;
    }

    if (i->type != IR_SYM) {
        return 0;
    }

    l->i = ((struct ir_sym *) i->ir)->idx;

    if (!scev_loop_writes(l, l->i, NULL)) {
        return 0;
    }

    return l->n->type != IR_SYM || !scev_loop_writes(l, ((struct ir_sym *) l->n->ir)->idx, NULL);
}

/* The counter grows by the same positive constant on each path. */
static bool loop_counter_step(struct scev_loop *l)
{
    struct scev_atom start = { .sym = l->i, .start = 1 };
    uint64_t         pos   = 0;

    scev_loop_writes(l, l->i, &pos);

    for (uint32_t rho = 0; rho < l->period; ++rho) {
        struct scev_linear *v = &l->vals[rho][pos];

        if (!v->ok || v->n == 0) {
            return 0;
        }

        for (int k = 0; k < v->n; ++k) {
            bool self = scev_atom_eq(v->atom[k], start);

            if ((self && v->c[k] != 1) || (!self && v->c[k] != 0)) {
                return 0;
            }
        }

        if (scev_linear_coef(v, start) != 1) {
            return 0;
        }

        if (rho > 0 && (int32_t) v->c0 != l->step) {
            return 0;
        }

        l->step = (int32_t) v->c0;
    }

    return l->step > 0;
}

/* Constant value `sym` has when control reaches the loop, if the
   straight line code in front of the loop sets it. */
static bool value_before(struct scev_loop *l, uint64_t sym, int32_t *value)
{
    struct ir_node *it = l->header->prev;

    while (it && it->type == IR_PHI) {
        it = it->prev;
    }

    while (it) {
        switch (it->type) {
        case IR_JUMP:
        case IR_COND:
        case IR_RET:
            return 0;
        case IR_STORE: {
            struct ir_store *store = it->ir;
            struct ir_sym   *dst   = store->idx->ir;

            if (!dst->deref && dst->idx == sym) {
                return int_imm(store->body, value);
            }
            break;
        }
        default:
            break;
        }

        /* Beginning of a basic block: control may come from
           elsewhere than the previous statement. */
        if (it->cfg.preds.count != 1 || vector_at(it->cfg.preds, 0) != it->prev) {
            return 0;
        }
        it = it->prev;
    }

    return 0;
}

static bool leaf_value(struct scev_loop *l, struct ir_node *ir, int32_t *value)
{
    if (int_imm(ir, value)) {
        return 1;
    }

    return value_before(l, ((struct ir_sym *) ir->ir)->idx, value);
}

/* Number of iterations, when constant. */
static bool loop_trip_count(struct scev_loop *l)
{
    int32_t bound = 0;

    if (!l->init_known || !leaf_value(l, l->n, &bound)) {
        return 0;
    }
    /* The counter must not wrap around before the end. */
    if ((int64_t) bound + l->step > INT32_MAX) {
        return 0;
    }

    int64_t span = (int64_t) bound - l->init + (l->inclusive ? 1 : 0);

    l->count = span <= 0 ? 0 : (span + l->step - 1) / l->step;
    return 1;
}

/**********************************************
 **                 Driver                   **
 **********************************************/
static bool expr_reads(struct ir_node *ir, uint64_t sym)
{
    if (!ir) {
        return 0;
    }

    switch (ir->type) {
    case IR_SYM:
        return ((struct ir_sym *) ir->ir)->idx == sym;
    case IR_BIN:
        return expr_reads(((struct ir_bin *) ir->ir)->lhs, sym) ||
               expr_reads(((struct ir_bin *) ir->ir)->rhs, sym);
    case IR_FN_CALL:
        for (struct ir_node *a = ((struct ir_fn_call *) ir->ir)->args; a; a = a->next) {
            if (expr_reads(a, sym)) {
                return 1;
            }
        }
        return 0;
    default:
        return 0;
    }
}

bool scev_used_outside(struct ir_fn_decl *decl, struct scev_loop *l, uint64_t sym)
{
    bool inside = 0;

    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it == l->header) {
            inside = 1;
        }

        if (!inside) {
            switch (it->type) {
            case IR_STORE: {
                struct ir_store *store = it->ir;
                struct ir_sym   *dst   = store->idx->ir;

                if (expr_reads(store->body, sym) || (dst->deref && dst->idx == sym)) {
                    return 1;
                }
                break;
            }
            case IR_COND:
                if (expr_reads(((struct ir_cond *) it->ir)->cond, sym)) {
                    return 1;
                }
                break;
            case IR_RET:
                if (expr_reads(((struct ir_ret *) it->ir)->body, sym)) {
                    return 1;
                }
                break;
            case IR_FN_CALL:
                if (expr_reads(it, sym)) {
                    return 1;
                }
                break;
            default:
                break;
            }
        }

        if (it == l->latch) {
            inside = 0;
        }
    }

    return 0;
}

bool scev_loop_analyze_ex(struct ir_fn_decl *decl, struct ir_node *latch, struct scev_loop *l, bool allow_poly)
{
    memset(l, 0, sizeof (*l));

    l->latch  = latch;
    l->header = ((struct ir_jump *) latch->ir)->target;

    if (!l->header || !ir_dominates(l->header, latch)) {
        return 0;
    }

    if (!loop_header(l) || !loop_entries(decl, l) || !loop_body_scan(l) || !loop_counter_find(l)) {
        return 0;
    }

    if (!loop_evolve(l) || !loop_counter_step(l)) {
        scev_loop_free(l);
        return 0;
    }

    /* Powers of the counter are understood only by users who ask. */
    if (l->poly && !allow_poly) {
        scev_loop_free(l);
        return 0;
    }

    l->init_known  = value_before(l, l->i, &l->init);
    l->count_known = loop_trip_count(l);

    return 1;
}

bool scev_loop_analyze(struct ir_fn_decl *decl, struct ir_node *latch, struct scev_loop *l)
{
    return scev_loop_analyze_ex(decl, latch, l, 0);
}

void scev_loop_free(struct scev_loop *l)
{
    weak_free(l->vals);
    l->vals = NULL;
}

bool scev_ssa_computed(struct ir_fn_decl *decl)
{
    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_PHI) {
            return 1;
        }
    }

    return 0;
}
