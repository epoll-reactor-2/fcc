/* ir_ops.h - Useful operations on IR.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_IR_OPS_H
#define WEAK_COMPILER_MIDDLE_END_IR_OPS_H

#include "util/vector.h"
#include <stdbool.h>

struct ir_node;
typedef vector_t(struct ir_node *) ir_vector_t;

/** Remove `ir` from IR. If `ir` is a first statement
    in list, update `list_head`. */
struct ir_node *ir_remove(struct ir_node *ir, struct ir_node **list_head);

struct ir_fn_decl;

/** Remove statement `ir` of `decl`. Jumps landing on it land on the
    statement following it instead. Returns that statement.

    \note CFG, dominator tree and SSA form are left stale, see
          ir_ssa_rebuild(). */
struct ir_node *ir_stmt_remove(struct ir_fn_decl *decl, struct ir_node *ir);

/** Put statement `new` in place of statement `old` of `decl`. Jumps
    landing on `old` land on `new` instead.

    \note CFG, dominator tree and SSA form are left stale, see
          ir_ssa_rebuild(). */
void ir_stmt_replace(
    struct ir_fn_decl *decl,
    struct ir_node    *old,
    struct ir_node    *new
);

#endif // WEAK_COMPILER_MIDDLE_END_IR_OPS_H