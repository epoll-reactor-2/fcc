/* unreachable.c - Unreachable code remove.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/opt/opt.h"
#include "middle_end/ir/ir.h"

really_inline static void mark_visited(bool *visited, struct ir_node *ir)
{
    visited[ir->instr_idx] = 1;
}

static void traverse(bool *visited, struct ir_node *ir)
{
    if (!ir) return;
    if (visited[ir->instr_idx]) return;

    switch (ir->type) {
    case IR_IMM:
    case IR_SYM:
    case IR_BIN:
    case IR_MEMBER:
    case IR_STORE:
    case IR_ALLOCA:
    case IR_ALLOCA_ARRAY:
    case IR_FN_CALL: {
        mark_visited(visited, ir);
        traverse(visited, ir->next);
        break;
    }
    case IR_JUMP: {
        struct ir_jump *jmp = ir->ir;
        mark_visited(visited, ir);
        traverse(visited, jmp->target);
        break;
    }
    case IR_COND: {
        struct ir_cond *cond = ir->ir;
        mark_visited(visited, ir);
        /* Both outcomes of the condition are reachable: the taken
           branch (`cond->target`) and the fallthrough one, which is
           the physically next instruction. */
        traverse(visited, cond->target);
        if (ir->next)
            traverse(visited, ir->next);
        break;
    }
    case IR_RET: {
        /* Don't traverse ret successor. */
        mark_visited(visited, ir);
        break;
    }
    default:
        break;
    }
}

static void cut(bool *visited, struct ir_fn_decl *decl)
{
    struct ir_node *it = decl->body;

    while (it) {
        /* Removal unlinks the node, so the successor is remembered
           in advance. */
        struct ir_node *next = it->next;

        if (!visited[it->instr_idx]) {
            struct ir_node *node = it;
            ir_remove(&node, &decl->body);
        }

        it = next;
    }
}

/* Traverse CFG and remove all unvisited nodes. */
void ir_opt_unreachable_code_fn_decl(struct ir_fn_decl *decl)
{
    bool visited[8192] = {0};

    traverse(visited, decl->body);
    cut(visited, decl);
}

void ir_opt_unreachable_code(struct ir_unit *ir)
{
    struct ir_node *it = ir->fn_decls;
    while (it) {
        ir_opt_unreachable_code_fn_decl(it->ir);
        it = it->next;
    }
}
