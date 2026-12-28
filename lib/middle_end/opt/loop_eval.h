/* loop_eval.h - Loops computed at compile time.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_OPT_LOOP_EVAL_H
#define WEAK_COMPILER_MIDDLE_END_OPT_LOOP_EVAL_H

#include <stdbool.h>
#include <stdint.h>

struct ir_fn_decl;
struct ir_node;

/** Maximum number of operations executed for one loop. A loop which
    needs more is left to run at run time. */
#define LOOP_EVAL_MAX_STEPS (1 << 25)

/** Maximum number of elements of local arrays one loop may access.
    Each of them may need a store after the loop. */
#define LOOP_EVAL_MAX_ELEMS 4096

/** Compute `l op r` on `float` as the target does: IEEE 754 single
    precision, round to nearest. Arithmetic gives a `float`,
    comparison gives 0 or 1.

    Nothing is computed out of or into infinity and NaN. They obey
    the same rules on the target, but it is not worth of relying on
    how each back end compares and stores them. */
bool loop_eval_float_arith(int op, double l, double r, double *out);
bool loop_eval_float_cmp(int op, double l, double r, int32_t *out);

/** Compute the loop closed by `back_edge` (jump or condition, which
    goes to the beginning of the loop) and replace it with stores of
    the values its variables have at the end, see loop_eval.c.

    \pre Computed CFG, dominator tree and SSA form, scev_fn_begin()
         and local_arrays_collect() called for `decl`.
    \return 1 if the loop was replaced. CFG, dominator tree and SSA
            form are stale then. */
bool loop_eval(struct ir_fn_decl *decl, struct ir_node *back_edge);

#endif // WEAK_COMPILER_MIDDLE_END_OPT_LOOP_EVAL_H
