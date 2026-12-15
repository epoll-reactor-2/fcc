/* ir_ops.c - Useful operations on IR.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ir.h"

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