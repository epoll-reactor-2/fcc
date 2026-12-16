/* ssa.h - Static single assignment routines.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_SSA_H
#define WEAK_COMPILER_MIDDLE_END_SSA_H

#include <stdint.h>
#include <stdbool.h>

struct ir_unit;

/** Compute dominator tree, dominance frontier and SSA form.

    \pre Computed CFG (ir_cfg_build()). */
void ir_ssa_build(struct ir_unit *unit);

/** Recompute CFG, dominator tree and SSA form from scratch.

    Transformations are free to move, insert and remove statements
    (keeping jump targets right) and to leave every derived analysis
    stale. This brings all of them back in sync with the IR list.
    Statement indices and versions are renumbered. */
void ir_ssa_rebuild(struct ir_unit *unit);

/** Leave SSA form: drop phi nodes and versions, recompute CFG.

    Back ends keep one storage slot per symbol and give phi nodes no
    meaning, so this changes nothing in the program. */
void ir_ssa_destroy(struct ir_unit *unit);

/** Recompute CFG after a transformation, and also dominator tree and
    SSA form if they were computed before (see ir_ssa_rebuild()).

    Optimizations which change control flow call this before they
    return, so optimizations can be combined in any order. */
void ir_ssa_restore(struct ir_unit *unit);

#endif // WEAK_COMPILER_MIDDLE_END_SSA_H
