/* ir_ops.h - Useful operations on IR.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_IR_OPS_H
#define WEAK_COMPILER_MIDDLE_END_IR_OPS_H

#include "front_end/lex/tok_type.h"
#include "util/compiler.h"
#include "util/vector.h"
#include <stdbool.h>
#include <stdint.h>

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

void ir_jumps_retarget(struct ir_node *from, struct ir_node *to);

really_inline static bool ir_eval_bin_imm(enum token_type op, int32_t l, int32_t r, int32_t *out)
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

#endif // WEAK_COMPILER_MIDDLE_END_IR_OPS_H