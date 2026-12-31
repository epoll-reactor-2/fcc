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
        if (it->instr_idx > max) {
            max = it->instr_idx;
        }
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
    while (join->prev && join->prev->type == IR_PHI) {
        join = join->prev;
    }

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

    if (prev) {
        prev->next = new;
    } else {
        decl->body = new;
    }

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
    ir_dominator_tree_changed();
    struct ir_node *idom = curr->idom;

    if (idom && idom != curr) {
        vector_foreach(idom->idom_back, i) {
            if (vector_at(idom->idom_back, i) == curr) {
                idom->idom_back.data[i] = new;
            }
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
   https://c9x.me/compile/bib/ssa.pdf

   DomFrontPlus and Work of the paper are arrays indexed by
   instruction index, which keep the number of the symbol iteration
   (`iter`), when node was put there. So they are not cleared for
   each symbol, which would cost O(symbols * instructions). Nodes,
   which are indexed, are statements of the function before phi
   insertion: assignments and their dominance frontiers. */
static void phi_insert(
    struct ir_fn_decl *decl,
    /* Key:   sym_idx
       Value: array of ir's */
    hashmap_t *assigns
) {
    ir_vector_t     w             = {0};
    /* Phi nodes are not produced by the IR generator, so they have no
       instruction index yet. Hand out indices which do not collide
       with the existing ones. */
    uint64_t        phi_instr_idx = ir_max_instr_idx(decl);
    uint64_t        instrs        = phi_instr_idx + 1;
    uint64_t       *has_phi       = weak_calloc(instrs, sizeof (uint64_t));
    uint64_t       *work          = weak_calloc(instrs, sizeof (uint64_t));
    uint64_t        iter          = 0;
    /* The first known phi node of the chain in front of a join point.
       Search of the head is continued from it, since chains of functions
       with thousands of variables are long. */
    struct ir_node **heads        = weak_calloc(instrs, sizeof (struct ir_node *));

    hashmap_foreach(assigns, sym_idx, __list) {
        /* `w` vector generally can be left uncleared, since algorithm
           assumes that we do something while it not empty. So now it
           guaranteed to be empty. */
        ir_vector_t *assign_list = (ir_vector_t *) __list;

        ++iter;

        vector_foreach(*assign_list, i) {
            struct ir_node *x = vector_at(*assign_list, i);

            work[x->instr_idx] = iter;
            vector_push_back(w, x);
        }

        while (w.count > 0) {
            struct ir_node *x = vector_back(w);
            vector_pop_back(w);

            vector_foreach(x->df, i) {
                struct ir_node *y = vector_at(x->df, i);

                assert(y->instr_idx < instrs);
                if (has_phi[y->instr_idx] == iter)
                    continue;

                /* Operands of the phi node are the control flow
                   predecessors of the join point. */
                struct ir_node *known = heads[y->instr_idx];
                struct ir_node *head = ir_phi_chain_head(known ? known : y);
                uint64_t       *preds = NULL;
                uint64_t        preds_cnt = head->cfg.preds.count;

                has_phi[y->instr_idx] = iter;
                heads[y->instr_idx] = head;

                if (preds_cnt < 2) {
                    /* Not a join point (anymore): nothing to merge. */
                    continue;
                }

                preds = weak_calloc(preds_cnt, sizeof (uint64_t));

                vector_foreach(head->cfg.preds, pred_i)
                    preds[pred_i] = vector_at(head->cfg.preds, pred_i)->instr_idx;

                struct ir_node *phi = ir_phi_init(sym_idx, preds, preds_cnt);

                weak_free(preds);

                phi->instr_idx = ++phi_instr_idx;

                ir_insert_before(decl, head, phi);
                heads[y->instr_idx] = phi;
                memcpy(&phi->meta, &y->meta, sizeof (struct meta));

                if (work[y->instr_idx] != iter) {
                    work[y->instr_idx] = iter;
                    vector_push_back(w, y);
                }
            }
        }
    }

    vector_free(w);
    weak_free(has_phi);
    weak_free(work);
    weak_free(heads);
}

/* Stack of SSA indices of a symbol. Top of the stack is the version
   which is live at the current point of the traversal. */
typedef vector_t(uint64_t) ssa_stack_t;

/* Renaming of all symbols of a function in one walk over the
   dominator tree (Cytron et al., "Search"). Symbols are renamed
   only if they are assigned in the function. */
struct ssa_rename_state {
    uint64_t      syms;
    /** Symbol is assigned in the function, so it is renamed. */
    bool         *renamed;
    ssa_stack_t  *stacks;
    /** Next SSA index of each symbol. */
    uint64_t     *versions;
};

static bool ssa_renamed(struct ssa_rename_state *st, uint64_t sym_idx)
{
    return sym_idx < st->syms && st->renamed[sym_idx];
}

static uint64_t ssa_stack_top(struct ssa_rename_state *st, uint64_t sym_idx)
{
    ssa_stack_t *stack = &st->stacks[sym_idx];

    /* Empty stack means a use of an uninitialized variable. Keep it
       deterministic instead of reading out of bounds. */
    if (stack->count == 0)
        return IR_NO_SSA_IDX;

    return vector_back(*stack);
}

/* New version of the symbol, defined by phi node or store. */
static uint64_t ssa_define(struct ssa_rename_state *st, uint64_t sym_idx)
{
    uint64_t idx = st->versions[sym_idx]++;
    vector_push_back(st->stacks[sym_idx], idx);
    return idx;
}

static void ssa_rename_sym(struct ir_node *ir, struct ssa_rename_state *st)
{
    if (!ir || ir->type != IR_SYM)
        return;

    struct ir_sym *sym = ir->ir;
    if (ssa_renamed(st, sym->idx))
        sym->ssa_idx = ssa_stack_top(st, sym->idx);
}

static void ssa_rename_bin(struct ir_node *ir, struct ssa_rename_state *st)
{
    if (!ir) {
        return;
    }

    if (ir->type == IR_SYM) {
        ssa_rename_sym(ir, st);
        return;
    }

    if (ir->type != IR_BIN) {
        return;
    }

    struct ir_bin *bin = ir->ir;
    ssa_rename_bin(bin->lhs, st);
    ssa_rename_bin(bin->rhs, st);
}

static void ssa_rename_cond(struct ir_node *ir, struct ssa_rename_state *st)
{
    struct ir_cond *cond = ir->ir;
    ssa_rename_bin(cond->cond, st);
}

static void ssa_rename_fn_call(struct ir_node *ir, struct ssa_rename_state *st)
{
    struct ir_fn_call *call = ir->ir;
    struct ir_node    *arg  = call->args;

    while (arg) {
        ssa_rename_bin(arg, st);
        arg = arg->next;
    }
}

/* Symbol, which is defined by phi node, or IR_NO_SSA_IDX. */
static uint64_t ssa_rename_phi(struct ir_node *ir, struct ssa_rename_state *st)
{
    struct ir_phi *phi = ir->ir;

    /* Phi node is a definition of the symbol, hence a new version. */
    if (!ssa_renamed(st, phi->sym_idx)) {
        return IR_NO_SSA_IDX;
    }

    phi->ssa_idx = ssa_define(st, phi->sym_idx);
    return phi->sym_idx;
}

/* Symbol, which is defined by store, or IR_NO_SSA_IDX. */
static uint64_t ssa_rename_store(struct ir_node *ir, struct ssa_rename_state *st)
{
    struct ir_store *store = ir->ir;

    /* Right hand side is read before the left hand side is defined. */
    switch (store->body->type) {
    case IR_BIN:
    case IR_SYM:
        ssa_rename_bin(store->body, st);
        break;
    case IR_FN_CALL:
        ssa_rename_fn_call(store->body, st);
        break;
    default:
        break;
    }

    if (store->idx->type != IR_SYM) {
        return IR_NO_SSA_IDX;
    }

    struct ir_sym *sym = store->idx->ir;

    /* `*p = x` reads `p`, it does not define it. */
    if (sym->deref) {
        ssa_rename_sym(store->idx, st);
        return IR_NO_SSA_IDX;
    }

    if (!ssa_renamed(st, sym->idx)) {
        return IR_NO_SSA_IDX;
    }

    sym->ssa_idx = ssa_define(st, sym->idx);
    return sym->idx;
}

static void ssa_rename_ret(struct ir_node *ir, struct ssa_rename_state *st)
{
    struct ir_ret *ret = ir->ir;

    if (ret->body) {
        ssa_rename_bin(ret->body, st);
    }
}

/* Fill the operand of each phi node of the join points reachable from
   `ir` with the version which is live at the end of `ir`. */
static void ssa_rename_phi_operands(struct ir_node *ir, struct ssa_rename_state *st)
{
    if (ir->type == IR_PHI) {
        return;
    }

    vector_foreach(ir->cfg.succs, i) {
        struct ir_node *head = vector_at(ir->cfg.succs, i);

        if (!head || head->type != IR_PHI) {
            continue;
        }

        struct ir_phi *first = head->ir;

        for (uint64_t j = 0; j < first->args_count; ++j) {
            if (first->args[j].instr_idx != ir->instr_idx) {
                continue;
            }

            for (struct ir_node *it = head; it && it->type == IR_PHI; it = it->next) {
                struct ir_phi *phi = it->ir;

                assert(j < phi->args_count);
                assert(phi->args[j].instr_idx == ir->instr_idx);

                if (ssa_renamed(st, phi->sym_idx)) {
                    phi->args[j].ssa_idx = ssa_stack_top(st, phi->sym_idx);
                }
            }
        }
    }
}

/* Rename uses and definitions of a statement. Symbol, which it
   defines, is returned, or IR_NO_SSA_IDX. */
static uint64_t ssa_rename_stmt(struct ir_node *ir, struct ssa_rename_state *st)
{
    uint64_t defined = IR_NO_SSA_IDX;

    switch (ir->type) {
    case IR_PHI:
        defined = ssa_rename_phi(ir, st);
        break;
    case IR_COND:
        ssa_rename_cond(ir, st);
        break;
    case IR_STORE:
        defined = ssa_rename_store(ir, st);
        break;
    case IR_RET:
        ssa_rename_ret(ir, st);
        break;
    case IR_FN_CALL:
        ssa_rename_fn_call(ir, st);
        break;
    default:
        break;
    }

    /* Operands of the phi nodes of the successors. */
    ssa_rename_phi_operands(ir, st);
    return defined;
}

/* Node of the dominator tree being walked. */
struct ssa_frame {
    struct ir_node *ir;
    /** Next child in `idom_back`. */
    uint64_t        child;
    /** Symbol, which version is popped, when subtree is done. */
    uint64_t        defined;
};

/* Preorder walk of the dominator tree. Dominator tree is built of
   statements, so straight line code makes chain as deep as the
   function is long. Walk is iterative, it would overflow stack
   otherwise. Version, which a statement defines, is live only in
   its subtree. */
static void ssa_rename(struct ir_node *root, struct ssa_rename_state *st, bool *visited)
{
    vector_t(struct ssa_frame) frames = {0};

    visited[root->instr_idx] = 1;
    vector_push_back(frames, ((struct ssa_frame) {
        .ir      = root,
        .child   = 0,
        .defined = ssa_rename_stmt(root, st)
    }));

    while (frames.count > 0) {
        struct ssa_frame *f  = &vector_back(frames);
        struct ir_node   *ir = f->ir;

        if (f->child < ir->idom_back.count) {
            struct ir_node *submissive = vector_at(ir->idom_back, f->child++);

            if (submissive == ir || visited[submissive->instr_idx]) {
                continue;
            }

            visited[submissive->instr_idx] = 1;
            /* `f` is invalid after push. */
            uint64_t defined = ssa_rename_stmt(submissive, st);
            vector_push_back(frames, ((struct ssa_frame) {
                .ir      = submissive,
                .child   = 0,
                .defined = defined
            }));
            continue;
        }

        if (f->defined != IR_NO_SSA_IDX) {
            vector_pop_back(st->stacks[f->defined]);
        }
        vector_pop_back(frames);
    }

    vector_free(frames);
}

void ir_ssa_build_fn(struct ir_fn_decl *decl)
{
    /* Key:   sym_idx
       Value: array of ir's */
    hashmap_t assigns = {0};

    assigns_collect(decl, &assigns);

    ir_dominator_tree(decl);
    ir_dominance_frontier(decl);
    phi_insert(decl, &assigns);

    struct ssa_rename_state st = {0};

    hashmap_foreach(&assigns, sym_idx, __) {
        (void) __;
        if (sym_idx + 1 > st.syms) {
            st.syms = sym_idx + 1;
    }
    }

    st.renamed  = weak_calloc(st.syms + 1, sizeof (bool));
    st.stacks   = weak_calloc(st.syms + 1, sizeof (ssa_stack_t));
    st.versions = weak_calloc(st.syms + 1, sizeof (uint64_t));

    hashmap_foreach(&assigns, sym_idx, __) {
        (void) __;
        st.renamed[sym_idx] = 1;
    }

    uint64_t  instrs  = ir_max_instr_idx(decl) + 1;
    bool     *visited = weak_calloc(instrs, sizeof (bool));

    if (decl->body && st.syms > 0) {
        ssa_rename(decl->body, &st, visited);
    }

    for (uint64_t i = 0; i < st.syms; ++i) {
        vector_free(st.stacks[i]);
    }
    weak_free(st.stacks);
    weak_free(st.renamed);
    weak_free(st.versions);
    weak_free(visited);
    assigns_destroy(&assigns);
}

void ir_ssa_build(struct ir_unit *unit)
{
    struct ir_node *it = unit->fn_decls;
    while (it) {
        struct ir_fn_decl *decl = it->ir;
        ir_ssa_build_fn(decl);
        it = it->next;
    }
}

/**********************************************
 **                 Rebuild                  **
 **********************************************/
static void ssa_reset_expr(struct ir_node *ir)
{
    if (!ir) {
        return;
    }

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
        for (struct ir_node *arg = call->args; arg; arg = arg->next) {
            ssa_reset_expr(arg);
        }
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
            ir_dominator_tree_changed();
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
        if (it->type == IR_PHI) {
            return 1;
        }

        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;
            struct ir_sym   *sym   = store->idx->ir;

            if (!sym->deref && sym->ssa_idx != IR_NO_SSA_IDX) {
                return 1;
            }
        }
    }

    return 0;
}

void ir_ssa_destroy(struct ir_unit *unit)
{
    for (struct ir_node *it = unit->fn_decls; it; it = it->next) {
        ssa_destroy(it->ir);
    }

    ir_cfg_build(unit);
}

void ir_ssa_restore(struct ir_unit *unit)
{
    bool ssa = 0;

    for (struct ir_node *it = unit->fn_decls; it; it = it->next) {
        ssa |= ssa_computed(it->ir);
    }

    if (ssa) {
        ir_ssa_rebuild(unit);
    } else {
        ir_ssa_destroy(unit);
    }
}

void ir_ssa_rebuild_fn(struct ir_fn_decl *decl)
{
    ssa_destroy(decl);
    ir_cfg_build_fn(decl);
    ir_ssa_build_fn(decl);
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
