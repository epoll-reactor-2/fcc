/* opt.h - IR-based optimizations.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_OPT_H
#define WEAK_COMPILER_MIDDLE_END_OPT_H

#include <stdbool.h>

struct ir_fn_decl;
struct ir_unit;

/** Invariant code motion.
   
    This is based on dominator tree analysis (probably).
   
    \pre Computed dominator tree. */
void ir_opt_motion(struct ir_unit *ir);

/** Constant and expressions folding.
   
    \todo Dead code elimination. This will make
          fold optimization much easier to understand
          and will separate folding from unused instructions
          analysis. */
void ir_opt_fold(struct ir_unit *ir);

/** Arithmetic optimizations.
   
        1. Negation laws:
           - A - (-B) = A + B
           -(-A) = A
   
        2. Double negation laws:
           - ~(~A) = A
   
        3. Bitwise complement laws:
           - ~A + 1 = -A
           - ~(-A) - 1 = A
   
        4. Zero laws:
           - A + 0 = A
           - A - 0 = A
           - A * 0 = 0
           - A & 0 = 0
           - A | 0 = A
   
        5. Identity laws:
           - A + (-A) = 0
           - A - A = 0
           - A * 1 = A
           - A & 1 = A
           - A | 1 = 1
   
        6. De Morgan's laws:
           - ~(A & B) = ~A | ~B
           - ~(A | B) = ~A & ~B
   
        7. Distributive laws:
           - A * (B + C) = (A * B) + (A * C)
           - A + (B * C) = (A + B) * (A + C)
   
        8. Associative laws:
           - (A + B) + C = A + (B + C)
           - (A * B) * C = A * (B * C)
   
        9. Commutative laws:
           - A + B = B + A
           - A * B = B * A
           - A & B = B & A
           - A | B = B | A */
void ir_opt_arith(struct ir_unit *ir);

/** Instruction reordering.
   
    This collects all alloca instructions in function
    in one place. Makes no really difference in case
    of interpreter, but in a real backend (ARM, x86_64)
    we can subtract stack pointer once in a function. */
void ir_opt_reorder(struct ir_unit *ir);

/** Closed form of loops.

    Counted loops whose live variables are sums, maybe depending on
    the counter modulo a period, are replaced with the value of these
    sums after the last iteration (`r += x` becomes `r += x * M`).
    The number of iterations M may be unknown.

    Other loops, whose inputs are all constants, are computed at
    compile time and replaced with their results: `int` and `float`
    series, products and recurrences, with any control flow inside.
    Elements of local arrays are such inputs and results too, see
    loop_eval.c.

    \pre Computed CFG and SSA form (ir_ssa_build()). Without SSA
         nothing is done. */
void ir_opt_closed_form(struct ir_unit *ir);

/** Full unrolling of loops.

    Counted loops with a constant number of iterations, whose body only
    computes integer variables, are replaced with copies of the body,
    up to a limit of statements.

    \pre Computed CFG and SSA form (ir_ssa_build()). Without SSA
         nothing is done. */
void ir_opt_unroll(struct ir_unit *ir);

/** One loop of `decl` transformed by the passes above, if possible.
    CFG, dominator tree and SSA form are stale after a change.

    \return 1 if a loop was transformed. */
bool ir_opt_closed_form_fn_decl(struct ir_fn_decl *decl);
bool ir_opt_unroll_fn_decl(struct ir_fn_decl *decl);

/** Loop transformations together. Closed form is preferred to
    unrolling, which grows with the number of iterations. Innermost
    loops go first, then their enclosing loops. */
void ir_opt_loops(struct ir_unit *ir);

/** Whole optimization pipeline.

    Runs all optimizations in a loop, until none of them can improve
    the IR any more. SSA form is computed by the pipeline itself and
    is left at the end, the result has valid CFG and no phi nodes. */
void ir_opt(struct ir_unit *ir);

/** Called by ir_opt() after each pass, also if the pass changed
    nothing. `round` is counted from 1, and is 0 for passes, which are
    run once around the loop. `ir` has functions only, no globals, and
    must not be changed. */
typedef void (*ir_opt_observer)(const char *pass, int round, struct ir_unit *ir);

/** Set observer of the pipeline, NULL (default) for none. */
void ir_opt_set_observer(ir_opt_observer fn);

/** Data flow analysis.
   
    Removes unreachable code and definitions whose values are never
    observed, and computes single-use temporaries in place of their
    use.

    \pre Computed CFG and SSA form (ir_ssa_build()). Without SSA
         nothing is done. */
void ir_opt_data_flow(struct ir_unit *ir);

void ir_opt_coalesce(struct ir_unit *ir);

#endif // WEAK_COMPILER_MIDDLE_END_OPT_H
