/* scev.h - Scalar evolution of counted loops.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_IR_SCEV_H
#define WEAK_COMPILER_MIDDLE_END_IR_SCEV_H

#include "front_end/lex/data_type.h"
#include <stdbool.h>
#include <stdint.h>

/** Limits of the analysis, loops beyond them are not analyzed. */
#define SCEV_MAX_TERMS   16
#define SCEV_MAX_VARS    32
#define SCEV_MAX_PERIOD  16

struct ir_fn_decl;
struct ir_node;

#define SCEV_MAX_POW 6

/** Either a variable not changed by the loop (invariant), or the value
    a variable changed by the loop had at the beginning of the current
    iteration (start = 1). */
struct scev_atom {
    uint64_t sym;
    bool     start;
    uint8_t  pw;
};

/** c0 + c[0] * atom[0] + c[1] * atom[1] + ...

    Coefficients wrap around modulo 2^32, as the arithmetic they
    describe. Not ok means the value is not known in this form. */
struct scev_linear {
    bool             ok;
    uint32_t         c0;
    int              n;
    struct scev_atom atom[SCEV_MAX_TERMS];
    uint32_t         c[SCEV_MAX_TERMS];
};

/** A counted loop, as laid out in the IR:

           (phi nodes)
       H:  [t = i < n]             optional, `if t != 0` below
           if i < n goto B         the condition
           jmp E
       B:  body                    stores and forward branches only
           ...
       J:  jmp H                   back edge
       E:  ...

    Conditions in the body must depend only on the counter modulo some
    period. For each residue the body is then straight line code, and
    each variable evolves by its own formula:

        vals[r][k] = value of vars[k] at the end of an iteration,
                     which started with i ≡ r (mod period),
                     in terms of the values at its beginning. */
struct scev_loop {
    struct ir_node     *header;
    struct ir_node     *cmp;      /* t = i < n, or NULL. */
    struct ir_node     *cond;
    struct ir_node     *exit;     /* jmp E */
    struct ir_node     *body;     /* B, first statement of the body. */
    struct ir_node     *latch;    /* J */
    struct ir_node     *after;    /* E */

    /* i < n, or i <= n after normalization. The counter grows by
       a positive constant step on each iteration. */
    uint64_t            i;
    struct ir_node     *n;
    bool                inclusive;
    int32_t             step;

    /* Value of the counter when the loop is entered, if constant. */
    bool                init_known;
    int32_t             init;

    /* Number of iterations, if constant. */
    bool                count_known;
    int64_t             count;

    /* No branches in the body. */
    bool                straight;
    /* Some statement of the body may trap (division by a variable),
       so it may not be dropped. */
    bool                traps;
    /* Number of store statements in the body. */
    uint64_t            body_stmts;

    /* Conditions depend on i mod period. */
    uint32_t            period;
    /* The evolution holds only while the counter is not negative
       (C remainder of a negative number is negative). */
    bool                nonneg;
    bool                poly;

    /* Variables written by the body. */
    uint64_t            vars_count;
    uint64_t            vars[SCEV_MAX_VARS];
    /* Same as `nonneg`, but only if the value of the variable at the
       end of an iteration is used. */
    bool                vars_nonneg[SCEV_MAX_VARS];
    /* vals[r][k], see above. */
    struct scev_linear (*vals)[SCEV_MAX_VARS];
};

/** Prepare analysis of loops of `decl`. Must be called before any
    other function here, once the IR of `decl` has changed. */
void scev_fn_begin(struct ir_fn_decl *decl);

/** Release memory used by the analysis. */
void scev_cleanup();

/** Type of `sym`, if it is a scalar `int` or `float` variable of the
    function given to scev_fn_begin(), whose value is changed only by
    stores to it (its address is never taken). */
bool scev_scalar_type(uint64_t sym, enum data_type *dt);

bool scev_loop_analyze_ex(struct ir_fn_decl *, struct ir_node *, struct scev_loop *, bool allow_poly);

/** Analyze the loop closed by `latch`, which is a jump.

    \pre Computed CFG and dominator tree.
    \return 1 if this is a counted loop of the shape described above,
            and `l` is filled. Then `l` must be released with
            scev_loop_free(). */
bool scev_loop_analyze(struct ir_fn_decl *decl, struct ir_node *latch, struct scev_loop *l);

void scev_loop_free(struct scev_loop *l);

/** Is `sym` read anywhere outside of the loop? */
bool scev_used_outside(struct ir_fn_decl *decl, struct scev_loop *l, uint64_t sym);

/** Symbol of the condition temporary in the header, if any. */
bool scev_loop_cmp_sym(struct scev_loop *l, uint64_t *sym);

/** live[k] tells if the value of vars[k] matters: it is read after
    the loop, it is the counter, or it is used to compute a live value
    on the next iteration. Other variables may be dropped. */
void scev_loop_live(struct ir_fn_decl *decl, struct scev_loop *l, bool *live);

bool     scev_atom_eq(struct scev_atom a, struct scev_atom b);
uint32_t scev_linear_coef(const struct scev_linear *l, struct scev_atom a);
bool     scev_linear_eq(const struct scev_linear *a, const struct scev_linear *b);

/** Compute `l op r` on `int` as the target does. Operations which
    can trap or which are not defined are not computed. */
bool scev_compute_int(int op, int32_t l, int32_t r, int32_t *out);

/** Is SSA form computed for `decl`? Loop analysis relies on the
    dominator tree it comes with. */
bool scev_ssa_computed(struct ir_fn_decl *decl);

#endif // WEAK_COMPILER_MIDDLE_END_IR_SCEV_H
