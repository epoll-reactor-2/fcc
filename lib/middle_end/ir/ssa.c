/* ssa.c - Static single assignment routines.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/ssa.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/dom.h"
#include "middle_end/ir/gen.h"
#include "middle_end/ir/ir_ops.h"
#include "util/alloc.h"
#include "util/hashmap.h"
#include "util/vector.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static void assigns_collect(struct ir_fn_decl *decl, hashmap_t *out)
{
    struct ir_node *it = decl->body;

    hashmap_reset(out, 256);

    while (it) {
        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;
            assert(store->idx->type == IR_SYM);
            struct ir_sym *sym = store->idx->ir;

            /* `*p = x` writes the pointee, `p` itself is only read. */
            if (sym->deref) {
                it = it->next;
                continue;
            }

            bool ok = 0;
            uint64_t addr = hashmap_get(out, sym->idx, &ok);

            /* Allocate new array on heap and map it like so
               sym_idx -> { assign_1, assign_2, ...} */
            ir_vector_t *list = ok
                ? (ir_vector_t *) addr
                : weak_calloc(1, sizeof (ir_vector_t));

            vector_push_back(*list, it);

            if (!ok)
                hashmap_put(out, sym->idx, (uint64_t) list);
        }

        it = it->next;
    }
}

static void assigns_destroy(hashmap_t *assigns)
{
    hashmap_foreach(assigns, k, v) {
        (void) k;
        ir_vector_t *list = (ir_vector_t *) v;
        vector_free(*list);
        weak_free(list);
    }
    hashmap_destroy(assigns);
}

static uint64_t ir_max_instr_idx(struct ir_fn_decl *decl)
{
    struct ir_node *it  = decl->body;
    uint64_t        max = 0;

    while (it) {
        if (it->instr_idx > max)
            max = it->instr_idx;
        it = it->next;
    }

    return max;
}

/* Phi nodes are inserted in front of a join point. Since more than
   one phi node can be attached to the same join point, they form a
   chain. This returns the first statement of such chain, that is,
   the node which owns the real control flow predecessors of the
   join point. */
static struct ir_node *ir_phi_chain_head(struct ir_node *join)
{
    while (join->prev && join->prev->type == IR_PHI)
        join = join->prev;

    return join;
}

/*  Insert `new` in front of `curr` and maintain

    - the IR list,
    - the CFG (predecessors and successors),
    - the dominator tree.

    (prev    ) -- next --> (curr    )
    (prev    ) <- prev --- (curr    )

    (prev    ) -- next --> (new     ) -- next --> (curr    )
    (prev    ) <- prev --- (new     ) <- prev --- (curr    )

    In the CFG `new` takes over all predecessors of `curr` and becomes
    the only predecessor of it. The same holds for the dominator tree:
    `new` is dominated by the immediate dominator of `curr` and
    immediately dominates `curr`. */
static void ir_insert_before(
    struct ir_fn_decl *decl,
    struct ir_node    *curr,
    struct ir_node    *new
) {
    struct ir_node *prev = curr->prev;

    /* 1. IR list. */
    new->prev = prev;
    new->next = curr;
    curr->prev = new;

    if (prev)
        prev->next = new;
    else
        decl->body = new;

    /* 2. CFG. `new` steals predecessors of `curr`. */
    vector_foreach(curr->cfg.preds, i) {
        struct ir_node *p = vector_at(curr->cfg.preds, i);

        vector_foreach(p->cfg.succs, j) {
            if (vector_at(p->cfg.succs, j) == curr)
                p->cfg.succs.data[j] = new;
        }

        vector_push_back(new->cfg.preds, p);
    }

    vector_clear(curr->cfg.preds);
    vector_push_back(curr->cfg.preds, new);
    vector_push_back(new->cfg.succs, curr);

    /* 3. Dominator tree. Phi node is placed between `curr` and its
          immediate dominator, so the traversal reaches it first. */
    struct ir_node *idom = curr->idom;

    if (idom && idom != curr) {
        vector_foreach(idom->idom_back, i) {
            if (vector_at(idom->idom_back, i) == curr)
                idom->idom_back.data[i] = new;
        }
        new->idom = idom;
    } else {
        /* `curr` is the root of the dominator tree. */
        new->idom = new;
    }

    curr->idom = new;
    vector_push_back(new->idom_back, curr);
}

/* This function implements algorithm given in
   https://c9x.me/compile/bib/ssa.pdf */
static void phi_insert(
    struct ir_fn_decl *decl,
    /* Key:   sym_idx
       Value: array of ir's */
    hashmap_t *assigns
) {
    /* Key:   ir
       Value: 1 | 0 */
    hashmap_t       dom_fron_plus = {0};
    /* Key:   ir
       Value: 1 | 0 */
    hashmap_t       work          = {0};
    ir_vector_t     w             = {0};
    /* Phi nodes are not produced by the IR generator, so they have no
       instruction index yet. Hand out indices which do not collide
       with the existing ones. */
    uint64_t        phi_instr_idx = ir_max_instr_idx(decl);

    hashmap_foreach(assigns, sym_idx, __list) {
        hashmap_reset(&dom_fron_plus, 256);
        hashmap_reset(&work, 256);
        /* `w` vector generally can be left uncleared, since algorithm
           assumes that we do something while it not empty. So now it
           guaranteed to be empty. */

        ir_vector_t *assign_list = (ir_vector_t *) __list;

        struct ir_node *it = decl->body;
        while (it) {
            hashmap_put(&dom_fron_plus, (uint64_t) it, 0);
            hashmap_put(&work, (uint64_t) it, 0);
            it = it->next;
        }

        vector_foreach(*assign_list, i) {
            struct ir_node *x = vector_at(*assign_list, i);
            uint64_t x_addr = (uint64_t) x;

            hashmap_put(&work, x_addr, 1);
            vector_push_back(w, x);
        }

        while (w.count > 0) {
            struct ir_node *x = vector_back(w);
            vector_pop_back(w);

            vector_foreach(x->df, i) {
                struct ir_node *y = vector_at(x->df, i);
                uint64_t y_addr = (uint64_t) y;

                bool ok = 0;
                uint64_t got = hashmap_get(&dom_fron_plus, y_addr, &ok);
                if (ok && got == 0) {
                    /* Operands of the phi node are the control flow
                       predecessors of the join point. */
                    struct ir_node *head = ir_phi_chain_head(y);
                    uint64_t       *preds = NULL;
                    uint64_t        preds_cnt = head->cfg.preds.count;

                    if (preds_cnt < 2) {
                        /* Not a join point (anymore): nothing to merge. */
                        hashmap_put(&dom_fron_plus, y_addr, 1);
                        continue;
                    }

                    preds = weak_calloc(preds_cnt, sizeof (uint64_t));

                    vector_foreach(head->cfg.preds, pred_i)
                        preds[pred_i] = vector_at(head->cfg.preds, pred_i)->instr_idx;

                    struct ir_node *phi = ir_phi_init(sym_idx, preds, preds_cnt);

                    weak_free(preds);

                    phi->instr_idx = ++phi_instr_idx;

                    ir_insert_before(decl, head, phi);
                    memcpy(&phi->meta, &y->meta, sizeof (struct meta));
                    hashmap_put(&dom_fron_plus, y_addr, 1);

                    ok = 0;
                    uint64_t val = hashmap_get(&work, y_addr, &ok);
                    if (ok && val == 0) {
                        hashmap_put(&work, y_addr, 1);
                        vector_push_back(w, y);
                    }
                }
            }
        }
    }

    vector_free(w);
    hashmap_destroy(&work);
    hashmap_destroy(&dom_fron_plus);
}

/* Stack of SSA indices of the symbol being renamed. Top of the stack
   is the version which is live at the current point of the traversal. */
typedef vector_t(uint64_t) ssa_stack_t;

static uint64_t ssa_idx;

static uint64_t ssa_stack_top(ssa_stack_t *stack)
{
    /* Empty stack means a use of an uninitialized variable. Keep it
       deterministic instead of reading out of bounds. */
    if (stack->count == 0)
        return IR_NO_SSA_IDX;

    return vector_back(*stack);
}

static void ssa_stack_push(ssa_stack_t *stack, uint64_t idx)
{
    vector_push_back(*stack, idx);
}

static void ssa_rename_sym(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack)
{
    if (!ir || ir->type != IR_SYM)
        return;

    struct ir_sym *sym = ir->ir;
    if (sym->idx == sym_idx)
        sym->ssa_idx = ssa_stack_top(stack);
}

static void ssa_rename_bin(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack)
{
    if (!ir)
        return;

    if (ir->type == IR_SYM) {
        ssa_rename_sym(ir, sym_idx, stack);
        return;
    }

    if (ir->type != IR_BIN)
        return;

    struct ir_bin *bin = ir->ir;
    ssa_rename_bin(bin->lhs, sym_idx, stack);
    ssa_rename_bin(bin->rhs, sym_idx, stack);
}

static void ssa_rename_cond(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack)
{
    struct ir_cond *cond = ir->ir;
    ssa_rename_bin(cond->cond, sym_idx, stack);
}

static void ssa_rename_fn_call(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack)
{
    struct ir_fn_call *call = ir->ir;
    struct ir_node    *arg  = call->args;

    while (arg) {
        ssa_rename_bin(arg, sym_idx, stack);
        arg = arg->next;
    }
}

static void ssa_rename_phi(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack)
{
    struct ir_phi *phi = ir->ir;

    /* Phi node is a definition of the symbol, hence a new version. */
    if (phi->sym_idx == sym_idx) {
        phi->ssa_idx = ssa_idx++;
        ssa_stack_push(stack, phi->ssa_idx);
    }
}

static void ssa_rename_store(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack)
{
    struct ir_store *store = ir->ir;

    /* Right hand side is read before the left hand side is defined. */
    switch (store->body->type) {
    case IR_BIN:
    case IR_SYM:
        ssa_rename_bin(store->body, sym_idx, stack);
        break;
    case IR_FN_CALL:
        ssa_rename_fn_call(store->body, sym_idx, stack);
        break;
    default:
        break;
    }

    if (store->idx->type == IR_SYM) {
        struct ir_sym *sym = store->idx->ir;

        /* `*p = x` reads `p`, it does not define it. */
        if (sym->deref) {
            ssa_rename_sym(store->idx, sym_idx, stack);
            return;
        }

        if (sym->idx == sym_idx) {
            sym->ssa_idx = ssa_idx++;
            ssa_stack_push(stack, sym->ssa_idx);
        }
    }
}

static void ssa_rename_ret(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack)
{
    struct ir_ret *ret = ir->ir;

    if (ret->body)
        ssa_rename_bin(ret->body, sym_idx, stack);
}

/* Fill the operand of each phi node of the join points reachable from
   `ir` with the version which is live at the end of `ir`. */
static void ssa_rename_phi_operands(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack)
{
    vector_foreach(ir->cfg.succs, i) {
        struct ir_node *it = vector_at(ir->cfg.succs, i);

        while (it && it->type == IR_PHI) {
            struct ir_phi *phi = it->ir;

            if (phi->sym_idx == sym_idx) {
                for (uint64_t j = 0; j < phi->args_count; ++j) {
                    if (phi->args[j].instr_idx == ir->instr_idx)
                        phi->args[j].ssa_idx = ssa_stack_top(stack);
                }
            }

            it = it->next;
        }
    }
}

static void ssa_rename(struct ir_node *ir, uint64_t sym_idx, ssa_stack_t *stack, bool *visited)
{
    if (visited[ir->instr_idx])
        return;

    visited[ir->instr_idx] = 1;

    /* Number of versions pushed by this statement. Everything pushed
       here is live only inside the subtree of the dominator tree. */
    uint64_t depth = stack->count;

    switch (ir->type) {
    case IR_PHI:
        ssa_rename_phi(ir, sym_idx, stack);
        break;
    case IR_COND:
        ssa_rename_cond(ir, sym_idx, stack);
        break;
    case IR_STORE:
        ssa_rename_store(ir, sym_idx, stack);
        break;
    case IR_RET:
        ssa_rename_ret(ir, sym_idx, stack);
        break;
    case IR_FN_CALL:
        ssa_rename_fn_call(ir, sym_idx, stack);
        break;
    default:
        break;
    }

    /* 1. Rename operands of the phi nodes of the successors. */
    ssa_rename_phi_operands(ir, sym_idx, stack);

    /* 2. Call recursive for dominator tree children. */
    vector_foreach(ir->idom_back, i) {
        struct ir_node *submissive = vector_at(ir->idom_back, i);

        if (submissive != ir)
            ssa_rename(submissive, sym_idx, stack, visited);
    }

    /* 3. Pop versions defined by this statement. */
    while (stack->count > depth)
        vector_pop_back(*stack);
}

void ir_ssa_build(struct ir_unit *unit)
{
    struct ir_node *it = unit->fn_decls;
    while (it) {
        struct ir_fn_decl *decl = it->ir;
        /* Key:   sym_idx
           Value: array of ir's */
        hashmap_t assigns     = {0};
        ssa_stack_t ssa_stack = {0};

        assigns_collect(decl, &assigns);

        ir_dominator_tree(decl);
        ir_dominance_frontier(decl);
        phi_insert(decl, &assigns);

        uint64_t  instrs  = ir_max_instr_idx(decl) + 1;
        bool     *visited = weak_calloc(instrs, sizeof (bool));

        hashmap_foreach(&assigns, sym_idx, __) {
            (void) __;

            memset(visited, 0, instrs * sizeof (bool));
            vector_clear(ssa_stack);
            ssa_idx = 0;

            ssa_rename(decl->body, sym_idx, &ssa_stack, visited);
        }

        weak_free(visited);
        vector_free(ssa_stack);

        it = it->next;

        assigns_destroy(&assigns);
    }
}

/**********************************************
 **                 Rebuild                  **
 **********************************************/
static void ssa_reset_expr(struct ir_node *ir)
{
    if (!ir)
        return;

    switch (ir->type) {
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;
        sym->ssa_idx = IR_NO_SSA_IDX;
        break;
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        ssa_reset_expr(bin->lhs);
        ssa_reset_expr(bin->rhs);
        break;
    }
    case IR_STORE: {
        struct ir_store *store = ir->ir;
        ssa_reset_expr(store->idx);
        ssa_reset_expr(store->body);
        break;
    }
    case IR_COND: {
        struct ir_cond *cond = ir->ir;
        ssa_reset_expr(cond->cond);
        break;
    }
    case IR_RET: {
        struct ir_ret *ret = ir->ir;
        ssa_reset_expr(ret->body);
        break;
    }
    case IR_FN_CALL: {
        struct ir_fn_call *call = ir->ir;
        for (struct ir_node *arg = call->args; arg; arg = arg->next)
            ssa_reset_expr(arg);
        break;
    }
    default:
        break;
    }
}

/* Drop phi nodes, versions and every analysis derived from the
   control flow, so that SSA can be computed from scratch. */
static void ssa_destroy(struct ir_fn_decl *decl)
{
    struct ir_node *it = decl->body;

    while (it) {
        struct ir_node *next = it->next;

        if (it->type == IR_PHI) {
            /* Phi nodes are never jump targets, see the generated
               jumps, which land on the first real statement. */
            ir_remove(it, &decl->body);
        } else {
            ssa_reset_expr(it);

            it->idom = NULL;
            vector_clear(it->idom_back);
            vector_clear(it->df);
            vector_clear(it->cfg.preds);
            vector_clear(it->cfg.succs);
        }

        it = next;
    }
}

static bool ssa_computed(struct ir_fn_decl *decl)
{
    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_PHI)
            return 1;

        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;
            struct ir_sym   *sym   = store->idx->ir;

            if (!sym->deref && sym->ssa_idx != IR_NO_SSA_IDX)
                return 1;
        }
    }

    return 0;
}

void ir_ssa_destroy(struct ir_unit *unit)
{
    for (struct ir_node *it = unit->fn_decls; it; it = it->next)
        ssa_destroy(it->ir);

    ir_cfg_build(unit);
}

void ir_ssa_restore(struct ir_unit *unit)
{
    bool ssa = 0;

    for (struct ir_node *it = unit->fn_decls; it; it = it->next)
        ssa |= ssa_computed(it->ir);

    if (ssa)
        ir_ssa_rebuild(unit);
    else
        ir_ssa_destroy(unit);
}

void ir_ssa_rebuild(struct ir_unit *unit)
{
    struct ir_node *it = unit->fn_decls;

    while (it) {
        ssa_destroy(it->ir);
        it = it->next;
    }

    ir_cfg_build(unit);
    ir_ssa_build(unit);
}

bool ir_ssa_computed(struct ir_fn_decl *decl)
{
    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_PHI) {
            return 1;
        }
    }

    return 0;
}

/*
Вновь кружатся осадки
Я в метели ищу силуэт
На плечах незашитый ватник
На снегу запорошенный след

На забытом Богом участке
В маленьком поле в лесу
Я узрел твой облик прекрасный

Я оставлю калитку открытой
Ты прости за косой забор
И тазы под текущей крышей
Я давно запустил этот дом

Пол скрипит от шагов одиноких
И чтобы дым мимо не проходил
Все отворены створки

Лишь для тебя в холодах января
Мои двери и окна распахнуты настежь
Лишь для тебя, погибель моя
Моё старое сердце распахнуто настежь
*/
