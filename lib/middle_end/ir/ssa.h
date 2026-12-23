/* ssa.h - Static single assignment routines.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_SSA_H
#define WEAK_COMPILER_MIDDLE_END_SSA_H

#include <stdbool.h>
#include <stdint.h>

struct ir_unit;
struct ir_fn_decl;

/** Compute dominator tree, dominance frontier and SSA form.

    \pre Computed CFG (ir_cfg_build()). */
void ir_ssa_build(struct ir_unit *unit);

/** Recompute CFG, dominator tree and SSA form from scratch. */
void ir_ssa_rebuild_fn(struct ir_fn_decl *decl);

/** Recompute CFG, dominator tree and SSA form from scratch. */
void ir_ssa_rebuild(struct ir_unit *unit);

/** Drop phi nodes and versions, recompute CFG. */
void ir_ssa_destroy(struct ir_unit *unit);

void ir_ssa_restore(struct ir_unit *unit);

bool ir_ssa_computed(struct ir_fn_decl *decl);

#endif // WEAK_COMPILER_MIDDLE_END_SSA_H
