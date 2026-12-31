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

    if (ir->prev) {
        ir->prev->next = ir->next;
    }

    if (ir->next) {
        ir->next->prev = ir->prev;
    }

    if (ir == *list_head) {
        *list_head = next;
    }

    /* We don't clear the IR value since it is spread
       across DDG/CFG arrays. After IR processing will
       be completed, `ir_unit_cleanup` will purge everything. */

    return next;
}

/* Jumps and conditions landing on `from` land on `to` instead. */
void ir_jumps_retarget(struct ir_node *from, struct ir_node *to)
{
    vector_foreach(from->jump_refs, i) {
        struct ir_node *ref = vector_at(from->jump_refs, i);
        switch (ref->type) {
        case IR_JUMP: {
            struct ir_jump *jump = ref->ir;
            jump->target = to;
            jump->idx = to->instr_idx;
            break;
        }
        case IR_COND: {
            struct ir_cond *cond = ref->ir;
            cond->target = to;
            cond->goto_label = to->instr_idx;
            break;
        }
        default:
            break;
        }
        vector_push_back(to->jump_refs, ref);
    }

    vector_clear(from->jump_refs);
}

struct ir_node *ir_stmt_remove(struct ir_fn_decl *decl, struct ir_node *ir)
{
    struct ir_node *to = ir->jump_refs.count > 0 ? ir->next : NULL;

    /* Jumps land on the first real statement of a join point,
       never on a phi node. */
    while (to && to->type == IR_PHI) {
        to = to->next;
    }

    if (to) {
        ir_jumps_retarget(ir, to);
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

    if (old->prev) {
        old->prev->next = new;
    } else {
        decl->body = new;
    }

    if (old->next) {
        old->next->prev = new;
    }

    new->instr_idx = old->instr_idx;
    memcpy(&new->meta, &old->meta, sizeof (new->meta));

    ir_jumps_retarget(old, new);

    old->prev = NULL;
    old->next = NULL;
}
