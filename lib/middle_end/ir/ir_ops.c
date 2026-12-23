/* ir_ops.c - Useful operations on IR.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ir.h"
#include <string.h>

struct ir_node *ir_remove(struct ir_node *ir, struct ir_node **list_head)
{
    struct ir_node *next = ir->next;

    if (ir->prev)
        ir->prev->next = ir->next;

    if (ir->next)
        ir->next->prev = ir->prev;

    if (ir == *list_head)
        *list_head = next;

    /* We don't clear the IR value since it is spread
       across DDG/CFG arrays. After IR processing will
       be completed, `ir_unit_cleanup` will purge everything. */

    return next;
}

/* Jumps and conditions landing on `from` land on `to` instead. */
static void jumps_retarget(
    struct ir_fn_decl *decl,
    struct ir_node    *from,
    struct ir_node    *to
) {
    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_JUMP) {
            struct ir_jump *jump = it->ir;

            if (jump->target == from) {
                jump->target = to;
                jump->idx    = to->instr_idx;
            }
        }

        if (it->type == IR_COND) {
            struct ir_cond *cond = it->ir;

            if (cond->target == from) {
                cond->target     = to;
                cond->goto_label = to->instr_idx;
            }
        }
    }
}

struct ir_node *ir_stmt_remove(struct ir_fn_decl *decl, struct ir_node *ir)
{
    struct ir_node *to = ir->next;

    /* Jumps land on the first real statement of a join point,
       never on a phi node. */
    while (to && to->type == IR_PHI) {
        to = to->next;
    }

    if (to) {
        jumps_retarget(decl, ir, to);
    }

    return ir_remove(ir, &decl->body);
}

void ir_stmt_replace(
    struct ir_fn_decl *decl,
    struct ir_node    *old,
    struct ir_node    *new
) {
    new->prev = old->prev;
    new->next = old->next;

    if (old->prev)
        old->prev->next = new;
    else
        decl->body = new;

    if (old->next)
        old->next->prev = new;

    new->instr_idx = old->instr_idx;
    memcpy(&new->meta, &old->meta, sizeof (new->meta));

    jumps_retarget(decl, old, new);

    old->prev = NULL;
    old->next = NULL;
}
