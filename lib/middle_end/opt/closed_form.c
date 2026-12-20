/* closed_form.c - Loops replaced with closed form expressions.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* A loop whose live variables are sums is replaced with the value of
   these sums after the last iteration:

       for (int i = 0; i < n; ++i) {
           r1 += a + b;
           r2 += i;
       }

   becomes

       r1 = r1 + (a + b) * M
       r2 = r2 + i * M + M * (M - 1) / 2
       i  = i + M

   where M is the number of iterations, n - i. This works for unknown
   `n` too. The loop condition is kept to guard this computation, so
   a loop which runs zero times still changes nothing.

   Sums may depend on the counter modulo a period (see scev.c), then
   each residue class of the counter is summed on its own:

       for (int i = 0; i < n; ++i) {
           if (i % 2 == 0) r += i;
           else            r -= i;
       }

   becomes

       r = r + (sum of even i in [i, n)) - (sum of odd i in [i, n))

   Counting the iterations of a residue class takes division of M by
   the period. M may not fit in a signed int, so the division is done
   by shifts if the period is a power of two. Otherwise M must fit:
   that holds if the counter starts at a known non-negative value.

   Semantics are those of the back ends: one storage slot per symbol,
   32-bit two's complement arithmetic. Sums are computed modulo 2^32
   exactly as the loop would compute them.

   A loop which has no such form, but whose every input is a constant
   (a series of floating point terms, a product, a recurrence), is
   computed at compile time instead, see loop_eval.c.

   \pre Computed CFG, dominator tree and SSA form (ir_ssa_build()).
        Without them nothing is done. */

#include "middle_end/opt/opt.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/opt/local_array.h"
#include "middle_end/opt/loop_emit.h"
#include "middle_end/opt/loop_eval.h"
#include "middle_end/opt/scev.h"
#include "middle_end/smt/smt.h"
#include "util/unreachable.h"
#include <stdio.h>
#include <string.h>

static bool pow2(uint32_t p)
{
    return (p & (p - 1)) == 0;
}

static uint32_t log2_of(uint32_t p)
{
    uint32_t k = 0;

    while ((1U << k) < p) {
        ++k;
    }
    return k;
}

/* Is the counter known to start at a non-negative value? Then it is
   never negative inside of the loop, and the number of iterations
   fits in a signed int. */
static bool closed_form_counter_nonneg(struct scev_loop *l)
{
    return l->init_known && l->init >= 0;
}

/* v changes on each iteration to v + D + c * i, where D does not
   depend on variables changed by the loop and c is a constant (any
   power of the counter, see scev_loop_analyze_ex()). D and c may
   depend on the residue of the counter. */
static bool closed_form_is_sum(struct scev_loop *l, struct scev_linear *v, struct scev_atom self)
{
    if (!v->ok || scev_linear_coef(v, self) != 1) {
        return 0;
    }

    for (int t = 0; t < v->n; ++t) {
        if (v->c[t] != 0 && v->atom[t].start
            && !scev_atom_eq(v->atom[t], self) && v->atom[t].sym != l->i) {
            return 0;
        }
    }

    return 1;
}

/* Each live variable v, other than the counter, must change on each
   iteration to

       v + D + c * i

   where D does not depend on variables changed by the loop and c is
   a constant. D and c may depend on the residue of the counter. */
static bool closed_form_possible(struct ir_fn_decl *decl, struct scev_loop *l, bool *live)
{
    bool     nonneg  = l->nonneg;
    uint64_t cmp     = 0;

    /* The body is dropped. */
    if (l->traps) {
        return 0;
    }

    /* Unknown bound: n - i iterations only for `i < n` by one. */
    if (!l->count_known && l->step != 1) {
        return 0;
    }

    /* The condition temporary keeps the value of the first check
       instead of the last one. */
    if (scev_loop_cmp_sym(l, &cmp) && scev_used_outside(decl, l, cmp)) {
        return 0;
    }

    scev_loop_live(decl, l, live);

    for (uint64_t k = 0; k < l->vars_count; ++k) {
        struct scev_atom self = { .sym = l->vars[k], .start = 1 };

        if (l->vars[k] == l->i || !live[k]) {
            continue;
        }

        if (l->vars_nonneg[k]) {
            nonneg = 1;
        }

        for (uint32_t rho = 0; rho < l->period; ++rho) {
            if (!closed_form_is_sum(l, &l->vals[rho][k], self)) {
                return 0;
            }
        }
    }

    if (nonneg && !closed_form_counter_nonneg(l)) {
        return 0;
    }

    if (l->period > 1) {
        /* Residue classes are visited one by one. */
        if (l->step != 1) {
            return 0;
        }

        /* Classes are found by the initial counter and M is divided
           by the period, see the beginning of the file. */
        if (!pow2(l->period) && !(l->init_known && (l->init >= 0 || l->count_known))) {
            return 0;
        }
    }

    return 1;
}

/* Iterations which start with i ≡ rho (mod period). */
struct closed_form_class {
    bool                done;
    /* Number of such iterations. */
    struct loop_operand cnt;
    /* The first counter value of the class. */
    struct loop_operand first;
    /* M * (M - 1) / 2 for `cnt`. */
    bool                tri_done;
    struct loop_operand tri;
    /* Sums of the m-th power of the counter over them. */
    uint32_t            psum_done;
    struct loop_operand psum[SCEV_MAX_POW + 1];
};

struct closed_form {
    struct scev_loop        *l;
    struct loop_emitter      e;
    /* Number of iterations. */
    struct loop_operand      m;
    /* M * (M - 1) / 2. */
    bool                     tri_done;
    struct loop_operand      tri;
    /* Sums of the m-th power of the counter over all iterations. */
    uint32_t                 usum_done;
    struct loop_operand      usum[SCEV_MAX_POW + 1];
    /* M = q * period + t. */
    bool                     qt_done;
    struct loop_operand      q;
    struct loop_operand      t;
    struct closed_form_class cls[SCEV_MAX_PERIOD];
};

static struct loop_operand closed_form_tri(struct closed_form *c)
{
    if (!c->tri_done) {
        c->tri      = loop_emit_triangle(&c->e, c->m);
        c->tri_done = 1;
    }

    return c->tri;
}

static void closed_form_qt(struct closed_form *c)
{
    uint32_t p = c->l->period;

    if (c->qt_done) {
        return;
    }

    if (c->m.imm) {
        c->q = loop_imm(c->m.value / p);
        c->t = loop_imm(c->m.value % p);
    } else if (pow2(p)) {
        c->q = loop_emit_lshr(&c->e, c->m, log2_of(p));
        c->t = loop_emit_bin(&c->e, TOK_BIT_AND, c->m, loop_imm(p - 1));
    } else {
        /* M fits in a signed int here. */
        c->q = loop_emit_bin(&c->e, TOK_SLASH, c->m, loop_imm(p));
        c->t = loop_emit_bin(&c->e, TOK_MOD,   c->m, loop_imm(p));
    }

    c->qt_done = 1;
}

/* Counter values i0, i0 + 1, ..., i0 + M - 1 of the class rho are

       first, first + p, first + 2 * p, ...

   where first = i0 + off, off = (rho - i0) mod p. There are q of them
   in the first q * p values, and one more among the last t values if
   off < t. */
static struct closed_form_class *closed_form_class(struct closed_form *c, uint32_t rho)
{
    struct closed_form_class *cls  = &c->cls[rho];
    struct scev_loop         *loop = c->l;
    uint32_t                  p    = loop->period;
    struct loop_operand       i    = loop_sym(loop->i);
    struct loop_operand       off  = {0};
    struct loop_operand       one  = {0};

    if (cls->done) {
        return cls;
    }

    closed_form_qt(c);

    if (loop->init_known) {
        off = loop_imm((uint32_t) ((((int64_t) rho - loop->init) % p + p) % p));
    } else {
        /* Power of two period, see closed_form_possible(). */
        off = loop_emit_bin(&c->e, TOK_MINUS, loop_imm(rho), i);
        off = loop_emit_bin(&c->e, TOK_BIT_AND, off, loop_imm(p - 1));
    }

    /* t < p always. */
    if (off.imm && off.value == p - 1) {
        one = loop_imm(0);
    } else {
        one = loop_emit_bin(&c->e, TOK_LT, off, c->t);
    }

    cls->cnt   = loop_emit_add(&c->e, c->q, one);
    cls->first = loop_emit_add(&c->e, i, off);
    cls->done  = 1;

    return cls;
}

/* Sums of k^j over k in [0, m), j <= SCEV_MAX_POW, modulo 2^32. With
   t = m * (m - 1) / 2 (exact, see loop_emit_triangle()):

       j = 0:  m
       j = 1:  t
       j = 2:  t * (2m - 1) / 3
       j = 3:  t^2
       j = 4:  t * (2m - 1) * (6t - 1) / 15
       j = 5:  t^2 * (4t - 1) / 3
       j = 6:  t * (2m - 1) * (12t^2 - 6t + 1) / 21

   Each of these is an integer, so a division by an odd number is the
   multiplication by its inverse modulo 2^32. Powers of two are
   already gone with `t`. */
#define INV3  0xAAAAAAABU
#define INV15 0xEEEEEEEFU
#define INV21 0x3CF3CF3DU

static struct loop_operand closed_form_faulhaber(struct loop_emitter *e, uint32_t j, struct loop_operand m, struct loop_operand t)
{
    struct loop_operand m2 = {0};
    struct loop_operand x  = {0};
    struct loop_operand t2 = {0};

    if (j >= 2 && j != 3 && j != 5) {
        m2 = loop_emit_add(e, loop_emit_mul(e, m, loop_imm(2)), loop_imm((uint32_t) -1));
    }

    switch (j) {
    case 0: return m;
    case 1: return t;
    case 2: return loop_emit_mul(e, loop_emit_mul(e, t, m2), loop_imm(INV3));
    case 3: return loop_emit_mul(e, t, t);
    case 4:
        x    = loop_emit_add(e, loop_emit_mul(e, t, loop_imm(6)), loop_imm((uint32_t) -1));
        return loop_emit_mul(e, loop_emit_mul(e, loop_emit_mul(e, t, m2), x), loop_imm(INV15));
    case 5:
        x    = loop_emit_add(e, loop_emit_mul(e, t, loop_imm(4)), loop_imm((uint32_t) -1));
        return loop_emit_mul(e, loop_emit_mul(e, loop_emit_mul(e, t, t), x), loop_imm(INV3));
    case 6:
        t2   = loop_emit_mul(e, t, t);
        x    = loop_emit_add(e, loop_emit_mul(e, t2, loop_imm(12)), loop_emit_mul(e, t, loop_imm((uint32_t) -6)));
        x    = loop_emit_add(e, x, loop_imm(1));
        return loop_emit_mul(e, loop_emit_mul(e, loop_emit_mul(e, t, m2), x), loop_imm(INV21));
    default:
        weak_fatal_error("Should not reach there.");
    }

    return loop_imm(0);
}

static uint32_t closed_form_binom(uint32_t n, uint32_t k)
{
    uint32_t r = 1;

    for (uint32_t j = 1; j <= k; ++j) {
        r = r * (n - k + j) / j;
    }
    return r;
}

/* Sum of (first + stride * k)^m over k in [0, cnt), by the binomial
   theorem:  sum_j C(m, j) * first^(m - j) * stride^j * sum(k^j). */
static struct loop_operand closed_form_power_sum(struct loop_emitter *e, uint32_t m, struct loop_operand first, uint32_t stride, struct loop_operand cnt, struct loop_operand tri)
{
    struct loop_operand fp[SCEV_MAX_POW + 1];
    struct loop_operand sum = loop_imm(0);
    uint32_t            sp  = 1;

    fp[0] = loop_imm(1);

    for (uint32_t k = 1; k <= m; ++k) {
        fp[k] = loop_emit_mul(e, fp[k - 1], first);
    }

    for (uint32_t j = 0; j <= m; ++j) {
        struct loop_operand f    = closed_form_faulhaber(e, j, cnt, tri);
        struct loop_operand coef = loop_imm(closed_form_binom(m, j) * sp);

        sum = loop_emit_add(e, sum, loop_emit_mul(e, loop_emit_mul(e, coef, fp[m - j]), f));
        sp *= stride;
    }

    return sum;
}

/* Sum of the m-th power of the counter over all iterations. */
static struct loop_operand closed_form_usum(struct closed_form *c, uint32_t m)
{
    if (!(c->usum_done & (1U << m))) {
        c->usum[m]     = closed_form_power_sum(&c->e, m, loop_sym(c->l->i), (uint32_t) c->l->step, c->m, closed_form_tri(c));
        c->usum_done  |= 1U << m;
    }
    return c->usum[m];
}

/* ... and over the iterations of a residue class. */
static struct loop_operand closed_form_csum(struct closed_form *c, struct closed_form_class *cls, uint32_t m)
{
    if (!cls->tri_done) {
        cls->tri      = loop_emit_triangle(&c->e, cls->cnt);
        cls->tri_done = 1;
    }
    if (!(cls->psum_done & (1U << m))) {
        uint32_t stride = c->l->period * (uint32_t) c->l->step;

        cls->psum[m]    = closed_form_power_sum(&c->e, m, cls->first, stride, cls->cnt, cls->tri);
        cls->psum_done |= 1U << m;
    }
    return cls->psum[m];
}

/* v = v + D + sum(ci[m] * i^m)  ->  D and ci. */
static struct scev_linear closed_form_split(struct scev_loop *l, struct scev_linear v, uint32_t ci[SCEV_MAX_POW + 1])
{
    memset(ci, 0, (SCEV_MAX_POW + 1) * sizeof (*ci));

    for (int t = 0; t < v.n; ++t) {
        if (!v.atom[t].start) {
            continue;
        }

        if (v.atom[t].sym == l->i) {
            ci[v.atom[t].pw + 1] += v.c[t];
        }
        v.c[t] = 0;
    }

    return v;
}

static bool closed_form_has_ci(const uint32_t ci[SCEV_MAX_POW + 1])
{
    for (uint32_t m = 1; m <= SCEV_MAX_POW; ++m) {
        if (ci[m] != 0) {
            return 1;
        }
    }
    return 0;
}

/* Total change of vars[k] over all iterations. */
static struct loop_operand closed_form_increment(struct closed_form *c, uint64_t k)
{
    struct scev_loop   *l       = c->l;
    struct loop_emitter *e      = &c->e;
    bool                uniform = 1;
    struct loop_operand inc     = loop_imm(0);
    uint32_t            ci[SCEV_MAX_POW + 1];

    for (uint32_t rho = 1; rho < l->period; ++rho) {
        if (!scev_linear_eq(&l->vals[rho][k], &l->vals[0][k])) {
            uniform = 0;
        }
    }

    /* D * M + sum(ci[m] * sum(i^m)) */
    if (uniform) {
        struct scev_linear d = closed_form_split(l, l->vals[0][k], ci);

        inc = loop_emit_mul(e, loop_emit_lin(e, &d), c->m);

        for (uint32_t m = 1; m <= SCEV_MAX_POW; ++m) {
            if (ci[m] != 0) {
                inc = loop_emit_add(e, inc, loop_emit_mul(e, loop_imm(ci[m]), closed_form_usum(c, m)));
            }
        }

        return inc;
    }

    /* Sum of D_rho * count_rho + ci_rho[m] * sum_rho(i^m). */
    for (uint32_t rho = 0; rho < l->period; ++rho) {
        struct scev_linear  d  = closed_form_split(l, l->vals[rho][k], ci);
        struct loop_operand dv = loop_emit_lin(e, &d);

        if ((dv.imm && dv.value == 0) && !closed_form_has_ci(ci)) {
            continue;
        }

        struct closed_form_class *cls = closed_form_class(c, rho);

        inc = loop_emit_add(e, inc, loop_emit_mul(e, dv, cls->cnt));

        for (uint32_t m = 1; m <= SCEV_MAX_POW; ++m) {
            if (ci[m] != 0) {
                inc = loop_emit_add(e, inc, loop_emit_mul(e, loop_imm(ci[m]), closed_form_csum(c, cls, m)));
            }
        }
    }

    return inc;
}

/* Stores of the values after M iterations, M being c->m. */
static void closed_form_emit(struct closed_form *c, const bool *live)
{
    struct scev_loop *l = c->l;

    for (uint64_t k = 0; k < l->vars_count; ++k) {
        if (l->vars[k] == l->i || !live[k]) {
            continue;
        }

        struct loop_operand inc = closed_form_increment(c, k);

        if (!inc.imm || inc.value != 0) {
            loop_emit_store(&c->e, l->vars[k], ir_bin_init(TOK_PLUS, loop_int_sym(l->vars[k]), loop_operand_node(inc)));
        }
    }

    /* The counter last, the sums above use its initial value. */
    struct loop_operand advance = loop_emit_mul(&c->e, c->m, loop_imm((uint32_t) l->step));
    loop_emit_store(&c->e, l->i, ir_bin_init(TOK_PLUS, loop_int_sym(l->i), loop_operand_node(advance)));
}

static void closed_form_smt(struct ir_fn_decl *decl, struct scev_loop *l, bool *live, struct closed_form *c);

static void closed_form(struct ir_fn_decl *decl, struct scev_loop *l, bool *live)
{
    /* What is left is a block guarded by the loop condition, as deep
       as the loop was. Branches of the body are gone. */
    uint64_t           depth = l->cond->meta.block_depth;
    struct closed_form c     = {
        .l = l,
        .e = { .decl = decl, .pos = l->body, .depth = depth }
    };

    /* Executed only if the first check of the condition holds, then
       the number of iterations is n - i (step is 1 here, unless the
       count is constant). */
    if (l->count_known) {
        c.m = loop_imm((uint32_t) l->count);
    } else {
        struct loop_operand n = l->n->type == IR_IMM
            ? loop_imm(((struct ir_imm *) l->n->ir)->imm.__int)
            : loop_sym(((struct ir_sym *) l->n->ir)->idx);

        c.m = loop_emit_bin(&c.e, TOK_MINUS, n, loop_sym(l->i));
        if (l->inclusive) {
            c.m = loop_emit_add(&c.e, c.m, loop_imm(1));
        }
    }

    closed_form_emit(&c, live);

    if (smt_verify_enabled()) {
        closed_form_smt(decl, l, live, &c);
    }

    /* The body runs once now and falls through to the exit. */
    struct ir_node *it = l->body;

    while (it != l->latch) {
        struct ir_node *next = it->next;

        if (it->type != IR_ALLOCA) {
            ir_stmt_remove(decl, it);
        } else if (it->meta.block_depth > depth) {
            it->meta.block_depth = depth;
        }

        it = next;
    }

    ir_stmt_remove(decl, l->latch);

    struct ir_cond *cond = l->cond->ir;
    cond->target     = c.e.first;
    cond->goto_label = c.e.first->instr_idx;
}

static bool closed_form_try(struct ir_fn_decl *decl, struct ir_node *latch)
{
    struct scev_loop l                   = {0};
    bool             live[SCEV_MAX_VARS] = {0};
    bool             ok                  = 0;

    if (!scev_loop_analyze_ex(decl, latch, &l, 1)) {
        return 0;
    }

    ok = closed_form_possible(decl, &l, live);

    if (ok) {
        closed_form(decl, &l, live);
    }

    scev_loop_free(&l);
    return ok;
}

/**********************************************
 **               Driver code                **
 **********************************************/

bool ir_opt_closed_form_fn_decl(struct ir_fn_decl *decl)
{
    if (!ir_ssa_computed(decl)) {
        return 0;
    }

    scev_fn_begin(decl);
    local_arrays_collect(decl);
    loop_emit_begin(decl);

    /* One loop at a time: CFG and dominators are stale afterwards.
       A formula costs nothing to find, so it goes first. */
    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_JUMP && closed_form_try(decl, it)) {
            return 1;
        }

        if (loop_eval(decl, it)) {
            return 1;
        }
    }

    return 0;
}

void ir_opt_closed_form(struct ir_unit *ir)
{
    /* Innermost loops first: an outer loop is not analyzed while it
       contains another one. */
    for (int round = 0; round < 64; ++round) {
        bool changed = 0;

        for (struct ir_node *it = ir->fn_decls; it; it = it->next) {
            changed |= ir_opt_closed_form_fn_decl(it->ir);
        }

        if (!changed) {
            break;
        }

        ir_ssa_rebuild(ir);
    }

    scev_cleanup();
    local_arrays_cleanup();
}

/**********************************************
 **               SMT routine                **
 **********************************************/

/* The emitted code, put in front of the body, is compared with the
   loop, see smt_verify_loop(). The invariant is the same formula for
   j iterations instead of M, emitted aside, in a scratch function. */
static void closed_form_smt(struct ir_fn_decl *decl, struct scev_loop *l, bool *live, struct closed_form *c)
{
    uint64_t          mark     = loop_emit_mark();
    struct ir_node   *end      = ir_jump_init(0);
    struct ir_fn_decl scratch  = { .name = decl->name, .body = end };
    uint64_t          observed[SCEV_MAX_VARS] = {0};
    uint64_t          observed_count          =  0;
    char              name[128]               = {0};
    struct closed_form s = {
        .l = l,
        .e = { .decl = &scratch, .pos = end, .depth = c->e.depth },
        .m = loop_sym(loop_emit_fresh())
    };

    closed_form_emit(&s, live);

    for (uint64_t k = 0; k < l->vars_count; ++k) {
        if (l->vars[k] == l->i || live[k]) {
            observed[observed_count++] = l->vars[k];
        }
    }

    /* What the analysis knows about the counter on entry. */
    struct smt_fact pre = { .sym = l->i, .value = (uint32_t) l->init };

    snprintf(name, sizeof (name), "closed_form %s line %d", decl->name, l->cond->line_no);

    struct smt_loop_spec spec = {
        .name           = name,
        .header         = l->header,
        .body           = l->body,
        .latch          = l->latch,
        .exit           = l->after,
        .summary        = { scratch.body, end },
        .summary_count  = s.m.sym,
        .repl           = { c->e.first, l->body },
        .trip_imm       = c->m.imm,
        .trip           = c->m.value,
        .trip_sym       = c->m.sym,
        .observed       = observed,
        .observed_count = observed_count,
        .pre            = &pre,
        .pre_count      = l->init_known,
        .split          = l->period
    };

    smt_verify_loop(&spec);

    for (struct ir_node *it = scratch.body; it;) {
        struct ir_node *next = it->next;
        ir_node_cleanup(it);
        it = next;
    }

    loop_emit_rewind(mark);
}
