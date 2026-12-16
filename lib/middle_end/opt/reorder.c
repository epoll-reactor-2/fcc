/* reorder.c - Instruction reordering.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/opt/opt.h"
#include "util/vector.h"

/* Move every declaration to the beginning of the function, keeping
   their relative order:

       int t0                     int t0
       t0 = 1                     int t1
       L1: int t1        -->      int t2
       t1 = t0                    t0 = 1
       int t2                     L1: t1 = t0
       ...                        ...

   A declaration only reserves storage, so it may be placed anywhere
   in front of the uses of the symbol. Jumps which landed on a moved
   declaration land on the next statement which stays in place.

   Statements are moved by pointers, not by indices, so the pass
   works on any IR, including IR after other optimizations, where
   indices do not reflect positions in the list any more. */
static bool ir_opt_reorder_fn_decl(struct ir_fn_decl *decl)
{
    ir_vector_t     allocas = {0};
    struct ir_node *it      = decl->body;
    struct ir_node *last    = NULL;

    /* Declarations which already form the prefix of the function
       stay where they are. */
    while (it && (it->type == IR_ALLOCA || it->type == IR_ALLOCA_ARRAY)) {
        last = it;
        it = it->next;
    }

    while (it) {
        struct ir_node *next = it->next;

        if (it->type == IR_ALLOCA || it->type == IR_ALLOCA_ARRAY) {
            ir_stmt_remove(decl, it);
            vector_push_back(allocas, it);
        }

        it = next;
    }

    vector_foreach(allocas, i) {
        struct ir_node *alloca = vector_at(allocas, i);
        struct ir_node *after  = last ? last->next : decl->body;

        alloca->prev = last;
        alloca->next = after;

        if (last)
            last->next = alloca;
        else
            decl->body = alloca;

        if (after)
            after->prev = alloca;

        /* Not inside of any loop or branch any more. */
        alloca->meta.block_depth = 0;

        last = alloca;
    }

    bool moved = allocas.count > 0;

    vector_free(allocas);

    return moved;
}

void ir_opt_reorder(struct ir_unit *ir)
{
    struct ir_node *it    = ir->fn_decls;
    bool            moved = 0;

    while (it) {
        moved |= ir_opt_reorder_fn_decl(it->ir);
        it = it->next;
    }

    if (moved)
        ir_ssa_restore(ir);
}
