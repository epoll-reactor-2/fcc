/* motion.c - Loop-invariant code motion.
 * Copyright (C) 2025 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* This optimization moves computations which produce the same value
   on every iteration out of the loop, in front of its header.

       int i = 0;                      int t = a * b;
       while (i < n) {        -->      int i = 0;
           int t = a * b;              while (i < n) {
           ...                             ...
       }                               }

   The analysis is driven by SSA form. In SSA each version of a symbol
   has exactly one definition, so "this operand does not change inside
   the loop" is answered by a single lookup: find the statement which
   defines the used version and ask whether it belongs to the loop.
   Without SSA the same question needs reaching definitions analysis.

   SSA also makes the transformation itself safe. The hoisted statement
   defines a version which is used only inside the loop, and moving the
   definition in front of the header can only extend the region it
   dominates, so every use stays dominated by its definition. In
   particular, hoisting out of a loop which performs zero iterations
   changes nothing observable: the version defined by the hoisted
   statement is not the one read after the loop (that one comes from a
   phi node).

   \pre Computed CFG                       (ir_cfg_build()).
   \pre Computed dominator tree, SSA form  (ir_ssa_build()).

   \note Instruction indices are left untouched, as in the other
         optimizations of this directory. They no longer reflect the
         position in the list, which is already the case after phi
         node insertion, so the CFG cannot be rebuilt from indices
         afterwards. This pass maintains the CFG and the dominator
         tree itself. */

#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/dom.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/opt/opt.h"
#include "util/alloc.h"
#include "util/hashmap.h"
#include "util/vector.h"
#include <assert.h>
#include <string.h>

/**********************************************
 **             Vector helpers               **
 **********************************************/
static void vector_replace_node(
    ir_vector_t    *v,
    struct ir_node *from,
    struct ir_node *to
) {
    vector_foreach(*v, i) {
        if (vector_at(*v, i) == from) {
            v->data[i] = to;
        }
    }
}

static void vector_remove_node(ir_vector_t *v, struct ir_node *n)
{
    vector_foreach_back(*v, i) {
        if (vector_at(*v, i) == n) {
            vector_erase(*v, i);
        }
    }
}

static bool vector_has_node(ir_vector_t *v, struct ir_node *n)
{
    vector_foreach(*v, i) {
        if (vector_at(*v, i) == n) {
            return 1;
        }
    }

    return 0;
}

/**********************************************
 **       Definitions of SSA versions        **
 **********************************************/
/* Key of the (symbol, version) pair in the definition map. Both
   components are small counters produced by the IR generator and
   the SSA pass respectively. */
static uint64_t def_key(uint64_t sym_idx, uint64_t ssa_idx)
{
    assert(sym_idx <= UINT32_MAX);
    assert(ssa_idx <= UINT32_MAX);

    return (sym_idx << 32) | ssa_idx;
}

/* Map each defined SSA version to the statement which defines it.
   Being able to build this map at all is the property of SSA this
   optimization relies on. */
static void defs_collect(struct ir_fn_decl *decl, hashmap_t *out)
{
    struct ir_node *it = decl->body;

    hashmap_reset_mixed(out, 256);

    while (it) {
        switch (it->type) {
        case IR_STORE: {
            struct ir_store *store = it->ir;

            if (store->idx->type == IR_SYM) {
                struct ir_sym *sym = store->idx->ir;

                if (sym->ssa_idx != IR_NO_SSA_IDX) {
                    hashmap_put(
                        out,
                        def_key(sym->idx, sym->ssa_idx),
                        (uint64_t) it
                    );
                }
            }
            break;
        }
        case IR_PHI: {
            struct ir_phi *phi = it->ir;

            if (phi->ssa_idx != IR_NO_SSA_IDX) {
                hashmap_put(
                    out,
                    def_key(phi->sym_idx, phi->ssa_idx),
                    (uint64_t) it
                );
            }
            break;
        }
        default:
            break;
        }

        it = it->next;
    }
}

/* Map each symbol to the statement which declares it. The
   interpreter reserves storage when it executes the declaration
   (see eval_alloca()), so a definition must never be moved in front
   of it. */
static void allocas_collect(struct ir_fn_decl *decl, hashmap_t *out)
{
    struct ir_node *it = decl->body;

    hashmap_reset_mixed(out, 256);

    while (it) {
        if (it->type == IR_ALLOCA) {
            struct ir_alloca *alloca = it->ir;
            hashmap_put(out, alloca->idx, (uint64_t) it);
        }

        if (it->type == IR_ALLOCA_ARRAY) {
            struct ir_alloca_array *alloca = it->ir;
            hashmap_put(out, alloca->idx, (uint64_t) it);
        }

        it = it->next;
    }
}

static struct ir_node *def_of(hashmap_t *defs, struct ir_sym *sym)
{
    bool     ok   = 0;
    uint64_t addr = 0;

    /* A symbol without a version is never stored to: a function
       parameter, or a variable which is only declared. Such a value
       cannot change inside a loop. */
    if (sym->ssa_idx == IR_NO_SSA_IDX) {
        return NULL;
    }

    addr = hashmap_get(defs, def_key(sym->idx, sym->ssa_idx), &ok);

    return ok ? (struct ir_node *) addr : NULL;
}

/**********************************************
 **              Aliasing guard              **
 **********************************************/
/* Symbols whose address is taken, which are reached through a
   pointer, or which are handed to a call are excluded from the
   optimization: a store to such a symbol may be observed through
   another name, which this pass does not track. */
static void aliased_collect_expr(struct ir_node *ir, hashmap_t *out)
{
    if (!ir) {
        return;
    }

    switch (ir->type) {
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;

        if (sym->deref || sym->addr_of) {
            hashmap_put(out, sym->idx, 1);
        }
        break;
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        aliased_collect_expr(bin->lhs, out);
        aliased_collect_expr(bin->rhs, out);
        break;
    }
    case IR_STORE: {
        struct ir_store *store = ir->ir;

        aliased_collect_expr(store->idx, out);
        aliased_collect_expr(store->body, out);
        break;
    }
    case IR_RET: {
        struct ir_ret *ret = ir->ir;

        aliased_collect_expr(ret->body, out);
        break;
    }
    case IR_COND: {
        struct ir_cond *cond = ir->ir;

        aliased_collect_expr(cond->cond, out);
        break;
    }
    case IR_FN_CALL: {
        struct ir_fn_call *call = ir->ir;
        struct ir_node    *arg  = call->args;

        /* Anything handed to a call escapes as far as this pass
           is concerned. */
        while (arg) {
            if (arg->type == IR_SYM) {
                struct ir_sym *sym = arg->ir;
                hashmap_put(out, sym->idx, 1);
            }

            aliased_collect_expr(arg, out);
            arg = arg->next;
        }
        break;
    }
    default:
        break;
    }
}

static void aliased_collect(struct ir_fn_decl *decl, hashmap_t *out)
{
    struct ir_node *it = decl->body;

    hashmap_reset_mixed(out, 256);

    while (it) {
        aliased_collect_expr(it, out);
        it = it->next;
    }
}

/**********************************************
 **              Loop detection              **
 **********************************************/
static uint64_t max_instr_idx(struct ir_fn_decl *decl)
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

/* Collect the body of the natural loop of the back edge
   `latch` -> `header`: the header itself plus every node which
   reaches the latch without passing through the header. */
static void loop_collect(
    struct ir_node *header,
    struct ir_node *latch,
    bool           *in_loop
) {
    ir_vector_t w = {0};

    in_loop[header->instr_idx] = 1;

    if (!in_loop[latch->instr_idx]) {
        in_loop[latch->instr_idx] = 1;
        vector_push_back(w, latch);
    }

    while (w.count > 0) {
        struct ir_node *n = vector_back(w);
        vector_pop_back(w);

        vector_foreach(n->cfg.preds, i) {
            struct ir_node *p = vector_at(n->cfg.preds, i);

            if (!in_loop[p->instr_idx]) {
                in_loop[p->instr_idx] = 1;
                vector_push_back(w, p);
            }
        }
    }

    vector_free(w);
}

/**********************************************
 **           Invariance analysis            **
 **********************************************/
/* An expression can be hoisted only if evaluating it has no effect
   besides producing a value. */
static bool expr_hoistable(struct ir_node *ir, hashmap_t *aliased)
{
    if (!ir) {
        return 0;
    }

    switch (ir->type) {
    case IR_IMM:
        return 1;
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;

        if (sym->deref || sym->addr_of) {
            return 0;
        }

        return !hashmap_has(aliased, sym->idx);
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        /* The preheader is reached even by a loop which performs zero
           iterations, so a hoisted computation may run where it
           previously did not. That is unobservable for arithmetic
           which cannot fail, but division and remainder can raise,
           so they stay inside the loop. */
        if (bin->op == TOK_SLASH || bin->op == TOK_MOD) {
            return 0;
        }

        return expr_hoistable(bin->lhs, aliased)
            && expr_hoistable(bin->rhs, aliased);
    }
    default:
        /* Calls, string literals, member accesses: not handled. */
        return 0;
    }
}

/* Every version used by the expression must be defined outside
   of the loop. */
static bool expr_invariant(
    struct ir_node *ir,
    hashmap_t      *defs,
    bool           *in_loop
) {
    if (!ir) {
        return 0;
    }

    switch (ir->type) {
    case IR_IMM:
        return 1;
    case IR_SYM: {
        struct ir_node *def = def_of(defs, ir->ir);

        if (!def) {
            return 1;
        }

        return !in_loop[def->instr_idx];
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        return expr_invariant(bin->lhs, defs, in_loop)
            && expr_invariant(bin->rhs, defs, in_loop);
    }
    default:
        return 0;
    }
}

/* Position requirements shared by everything this pass moves. */
static bool stmt_movable(
    struct ir_node *ir,
    struct ir_node *latch,
    const bool     *in_loop
) {
    /* Hoist only what the loop executes on every iteration. A
       statement guarded by a condition inside the loop stays where it
       is: moving it would make it run on iterations which used to
       skip it. */
    if (!ir_dominates(ir, latch)) {
        return 0;
    }

    /* Exactly one successor, the following statement. Holds for
       declarations and stores, not for jumps and conditions. */
    if (ir->cfg.succs.count != 1) {
        return 0;
    }

    if (vector_at(ir->cfg.succs, 0) != ir->next) {
        return 0;
    }

    /* Every path into the statement must come from inside the loop.
       Otherwise it is a join of a path which bypasses the loop, and
       moving it would alter that path as well. */
    if (ir->cfg.preds.count == 0) {
        return 0;
    }

    vector_foreach(ir->cfg.preds, i) {
        if (!in_loop[vector_at(ir->cfg.preds, i)->instr_idx]) {
            return 0;
        }
    }

    return 1;
}

/* Does this statement read `sym_idx` as an instruction operand?
   Phi nodes are deliberately not considered: they are annotations
   which no back end of this compiler executes. */
static bool expr_uses_sym(struct ir_node *ir, uint64_t sym_idx)
{
    if (!ir) {
        return 0;
    }

    switch (ir->type) {
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;
        return sym->idx == sym_idx;
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        return expr_uses_sym(bin->lhs, sym_idx)
            || expr_uses_sym(bin->rhs, sym_idx);
    }
    default:
        return 0;
    }
}

static bool stmt_uses_sym(struct ir_node *ir, uint64_t sym_idx)
{
    switch (ir->type) {
    case IR_STORE: {
        struct ir_store *store = ir->ir;

        /* The destination is a definition, not a use. */
        return expr_uses_sym(store->body, sym_idx);
    }
    case IR_COND: {
        struct ir_cond *cond = ir->ir;
        return expr_uses_sym(cond->cond, sym_idx);
    }
    case IR_RET: {
        struct ir_ret *ret = ir->ir;
        return expr_uses_sym(ret->body, sym_idx);
    }
    case IR_FN_CALL: {
        struct ir_fn_call *call = ir->ir;
        struct ir_node    *arg  = call->args;

        while (arg) {
            if (expr_uses_sym(arg, sym_idx)) {
                return 1;
            }
            arg = arg->next;
        }

        return 0;
    }
    default:
        return 0;
    }
}

/* SSA versions prove that the right hand side does not change, but
   the back ends of this compiler keep one storage slot per symbol and
   ignore phi nodes, so the move must also be sound for the symbol as
   a whole:

     - it must be the only definition of the symbol in the loop,
       otherwise another iteration would overwrite the value that was
       computed once in the preheader;

     - it must dominate every read of the symbol in the loop,
       otherwise a read which used to see the value from before the
       loop on the first iteration would now see the hoisted one. */
static bool dst_sound_in_loop(
    struct ir_fn_decl *decl,
    struct ir_node    *def,
    uint64_t           sym_idx,
    const bool        *in_loop
) {
    struct ir_node *it = decl->body;

    while (it) {
        if (in_loop[it->instr_idx] && it != def) {
            if (it->type == IR_STORE) {
                struct ir_store *store = it->ir;

                if (store->idx->type == IR_SYM) {
                    struct ir_sym *sym = store->idx->ir;

                    if (sym->idx == sym_idx) {
                        return 0;
                    }
                }
            }

            if (stmt_uses_sym(it, sym_idx) && !ir_dominates(def, it)) {
                return 0;
            }
        }

        it = it->next;
    }

    return 1;
}

/* Does the expression read symbol `sym_idx` in a version which may
   carry the value produced by `def`, namely the version `def` defines
   or the one of any phi node? A version without a definition is
   treated the same, nothing is known about it. */
static bool expr_reads_merged(
    struct ir_node *ir,
    uint64_t        sym_idx,
    struct ir_node *def,
    hashmap_t      *defs
) {
    if (!ir) {
        return 0;
    }

    switch (ir->type) {
    case IR_SYM: {
        struct ir_sym  *sym = ir->ir;
        struct ir_node *got = NULL;

        if (sym->idx != sym_idx) {
            return 0;
        }

        got = def_of(defs, sym);

        return !got || got == def || got->type == IR_PHI;
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        return expr_reads_merged(bin->lhs, sym_idx, def, defs)
            || expr_reads_merged(bin->rhs, sym_idx, def, defs);
    }
    case IR_FN_CALL: {
        struct ir_fn_call *call = ir->ir;

        for (struct ir_node *arg = call->args; arg; arg = arg->next) {
            if (expr_reads_merged(arg, sym_idx, def, defs)) {
                return 1;
            }
        }

        return 0;
    }
    default:
        return 0;
    }
}

/* The preheader is executed even when the loop performs no iteration
   at all, so a hoisted definition overwrites the storage slot of the
   symbol on a path where it used to keep its value from before the
   loop. In SSA terms, the value read after the loop comes from a phi
   node which merges the version defined before the loop with the one
   defined by the hoisted statement. Such reads must not exist.

       int t = 100;               int t = 100;
       while (i < 0) {    -->     t = a * b;        <- wrong, t is 200
           t = a * b;             while (i < 0) {
       }                              ...
       return t;                  return t; */
static bool dst_dead_outside_loop(
    struct ir_fn_decl *decl,
    struct ir_node    *def,
    uint64_t           sym_idx,
    hashmap_t         *defs,
    const bool        *in_loop
) {
    for (struct ir_node *it = decl->body; it; it = it->next) {
        struct ir_node *expr[2] = {0};

        if (in_loop[it->instr_idx]) {
            continue;
        }

        switch (it->type) {
        case IR_STORE: {
            struct ir_store *store = it->ir;
            expr[0] = store->body;
            /* `*p = x` reads `p`. */
            expr[1] = ((struct ir_sym *) store->idx->ir)->deref
                ? store->idx
                : NULL;
            break;
        }
        case IR_COND:
            expr[0] = ((struct ir_cond *) it->ir)->cond;
            break;
        case IR_RET:
            expr[0] = ((struct ir_ret *) it->ir)->body;
            break;
        case IR_FN_CALL:
            expr[0] = it;
            break;
        default:
            break;
        }

        for (int i = 0; i < 2; ++i) {
            if (expr_reads_merged(expr[i], sym_idx, def, defs)) {
                return 0;
            }
        }
    }

    return 1;
}

static bool stmt_invariant(
    struct ir_fn_decl *decl,
    struct ir_node    *ir,
    struct ir_node    *header,
    struct ir_node    *latch,
    hashmap_t         *defs,
    hashmap_t         *aliased,
    hashmap_t         *allocas,
    bool              *in_loop
) {
    struct ir_store *store = NULL;
    struct ir_sym   *dst   = NULL;

    if (ir == header) {
        return 0;
    }

    /* A declaration computes nothing, so it is invariant by itself.
       Moving it out matters twice over: it lets the definitions which
       use the slot follow, and the interpreter reserves a fresh slot
       on every execution (see push()), so a declaration left inside a
       loop consumes stack proportional to the iteration count. */
    if (ir->type == IR_ALLOCA) {
        return stmt_movable(ir, latch, in_loop);
    }

    if (ir->type != IR_STORE) {
        return 0;
    }

    store = ir->ir;

    if (store->idx->type != IR_SYM) {
        return 0;
    }

    dst = store->idx->ir;

    /* Without a version we cannot prove single assignment, which the
       whole reasoning of this pass rests on. This is also what makes
       the optimization a no-op when SSA was not computed. */
    if (dst->ssa_idx == IR_NO_SSA_IDX) {
        return 0;
    }

    if (dst->deref || dst->addr_of || hashmap_has(aliased, dst->idx)) {
        return 0;
    }

    /* The declaration of the symbol must already be in scope in the
       preheader. A declaration still inside the loop is hoisted on
       its own in an earlier round, after which this definition
       follows it. */
    {
        bool     ok    = 0;
        uint64_t addr  = hashmap_get(allocas, dst->idx, &ok);

        if (ok) {
            struct ir_node *alloca = (struct ir_node *) addr;

            if (in_loop[alloca->instr_idx]) {
                return 0;
            }
        }
    }

    if (!expr_hoistable(store->body, aliased)) {
        return 0;
    }

    if (!expr_invariant(store->body, defs, in_loop)) {
        return 0;
    }

    /* Position checks are cheap, scans of the whole function below
       are done only for statements which may move. */
    if (!stmt_movable(ir, latch, in_loop)) {
        return 0;
    }

    if (!dst_sound_in_loop(decl, ir, dst->idx, in_loop)) {
        return 0;
    }

    return dst_dead_outside_loop(decl, ir, dst->idx, defs, in_loop);
}

/**********************************************
 **              Transformation              **
 **********************************************/

static void jump_unref(struct ir_node *target, struct ir_node *ref)
{
    for (uint64_t i = 0; i < target->jump_refs.count; ) {
        if (vector_at(target->jump_refs, i) == ref) {
            vector_at(target->jump_refs, i) = vector_back(target->jump_refs);
            vector_pop_back(target->jump_refs);
        } else {
            ++i;
        }
    }
}

static void jump_retarget(
    struct ir_node *ref,
    struct ir_node *from,
    struct ir_node *to
) {
    if (from == to) {
        return;
    }

    jump_unref(from, ref);
    vector_push_back(to->jump_refs, ref);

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
        __builtin_unreachable();
    }
}

static void jumps_retarget(
    struct ir_fn_decl *decl,
    struct ir_node *from,
    struct ir_node *to
) {
    while (to && to->type == IR_PHI) {
        to = to->next;
    }

    if (!to || from == to) {
        return;
    }

    struct ir_node *it = decl->body;

    while (it) {
        if (it->type == IR_JUMP) {
            struct ir_jump *jump = it->ir;

            if (jump->target == from) {
                jump_retarget(it, from, to);
            }
        } else if (it->type == IR_COND) {
            struct ir_cond *cond = it->ir;

            if (cond->target == from) {
                jump_retarget(it, from, to);
            }
        }

        it = it->next;
    }
}

static void stmt_detach(struct ir_fn_decl *decl, struct ir_node *ir)
{
    struct ir_node *prev = ir->prev;
    struct ir_node *next = ir->next;
    struct ir_node *idom = ir->idom;

    assert(prev && next);

    /* Dominator tree. */
    ir_dominator_tree_changed();
    if (idom && idom != ir) {
        vector_foreach(ir->idom_back, i) {
            struct ir_node *child = vector_at(ir->idom_back, i);

            if (child == ir) {
                continue;
            }

            child->idom = idom;

            if (!vector_has_node(&idom->idom_back, child)) {
                vector_push_back(idom->idom_back, child);
            }
        }

        vector_remove_node(&idom->idom_back, ir);
    }

    vector_clear(ir->idom_back);

    /* CFG: every predecessor now flows into our successor. */
    vector_foreach(ir->cfg.preds, i) {
        struct ir_node *p = vector_at(ir->cfg.preds, i);

        vector_replace_node(&p->cfg.succs, ir, next);

        if (!vector_has_node(&next->cfg.preds, p)) {
            vector_push_back(next->cfg.preds, p);
        }
    }

    vector_remove_node(&next->cfg.preds, ir);

    /* Anything jumping here must jump to our successor instead. */
    jumps_retarget(decl, ir, next);

    vector_clear(ir->cfg.preds);
    vector_clear(ir->cfg.succs);

    /* IR list. */
    prev->next = next;
    next->prev = prev;

    ir->prev = NULL;
    ir->next = NULL;
}

/* Place `ir` in the preheader of the loop: directly in front of
   `header`, on the paths which enter the loop from outside. The back
   edge keeps targeting the header, so the hoisted statement runs
   once instead of on every iteration. */
static void stmt_attach_preheader(
    struct ir_fn_decl *decl,
    struct ir_node    *ir,
    struct ir_node    *header,
    bool              *in_loop
) {
    struct ir_node *h_prev = header->prev;
    struct ir_node *h_idom = header->idom;
    ir_vector_t     entry  = {0};

    /* IR list. */
    ir->prev = h_prev;
    ir->next = header;
    header->prev = ir;

    if (h_prev) {
        h_prev->next = ir;
    } else {
        decl->body = ir;
    }

    /* CFG: take over the predecessors which are not part of the loop. */
    vector_foreach(header->cfg.preds, i) {
        struct ir_node *p = vector_at(header->cfg.preds, i);

        if (!in_loop[p->instr_idx]) {
            vector_push_back(entry, p);
        }
    }

    vector_foreach(entry, i) {
        struct ir_node *p = vector_at(entry, i);

        vector_replace_node(&p->cfg.succs, header, ir);
        vector_remove_node(&header->cfg.preds, p);
        vector_push_back(ir->cfg.preds, p);
    }

    vector_push_back(ir->cfg.succs, header);
    vector_push_back(header->cfg.preds, ir);

    vector_free(entry);

    /* Dominator tree: the preheader is dominated by whatever dominated
       the header, and dominates the header in turn. */
    ir_dominator_tree_changed();
    if (h_idom && h_idom != header) {
        vector_replace_node(&h_idom->idom_back, header, ir);
        ir->idom = h_idom;
    } else {
        /* The header was the root of the dominator tree. */
        ir->idom = ir;
    }

    header->idom = ir;
    vector_push_back(ir->idom_back, header);

    /* The statement is not part of the loop body any more, neither
       for the dump indentation nor for the analysis: it belongs to
       the block the loop is in. */
    ir->meta.block_depth = meta_block_depth_outer(header->meta.block_depth);

    in_loop[ir->instr_idx] = 0;
}

/* Hoist everything invariant out of the loop of the back edge
   `latch` -> `header`. Returns the number of moved statements. */
static uint64_t loop_hoist(
    struct ir_fn_decl *decl,
    struct ir_node    *header,
    struct ir_node    *latch,
    hashmap_t         *defs,
    hashmap_t         *aliased,
    hashmap_t         *allocas,
    bool              *in_loop
) {
    uint64_t moved = 0;
    bool     again = 1;

    /* Hoisting a statement can make the statements which consume its
       result invariant, so repeat until nothing moves. Scan goes on
       after a moved statement: starting over from the header after
       each one would visit the loop once per moved statement. */
    while (again) {
        struct ir_node *it = header;

        again = 0;

        while (it) {
            struct ir_node *next = it->next;
            bool            last = it == latch;

            if (in_loop[it->instr_idx] &&
                stmt_invariant(decl, it, header, latch, defs, aliased,
                               allocas, in_loop)) {
                stmt_detach(decl, it);
                stmt_attach_preheader(decl, it, header, in_loop);

                ++moved;
                again = 1;
            }

            if (last) {
                break;
            }

            it = next;
        }
    }

    return moved;
}

static uint64_t ir_opt_motion_fn_decl(struct ir_fn_decl *decl)
{
    hashmap_t  defs    = {0};
    hashmap_t  aliased = {0};
    hashmap_t  allocas = {0};
    uint64_t   instrs  = max_instr_idx(decl) + 1;
    bool      *in_loop = weak_calloc(instrs, sizeof (bool));
    uint64_t   moved   = 0;
    bool       again   = 1;

    defs_collect(decl, &defs);
    aliased_collect(decl, &aliased);
    allocas_collect(decl, &allocas);

    /* One round hoists out of one loop level. Repeating lets code
       travel outwards through a nest of loops. */
    while (again) {
        struct ir_node *it = decl->body;

        again = 0;

        while (it) {
            /* A CFG edge to a node which dominates its source is a
               back edge, and its target is a loop header. */
            vector_foreach(it->cfg.succs, i) {
                struct ir_node *succ = vector_at(it->cfg.succs, i);
                uint64_t        got  = 0;

                if (succ == it || !ir_dominates(succ, it)) {
                    continue;
                }

                memset(in_loop, 0, instrs * sizeof (bool));
                loop_collect(succ, it, in_loop);

                got = loop_hoist(
                    decl, succ, it, &defs, &aliased, &allocas, in_loop
                );

                if (got > 0) {
                    moved += got;
                    again  = 1;
                }
            }

            if (again) {
                break;
            }

            it = it->next;
        }
    }

    weak_free(in_loop);
    hashmap_destroy(&allocas);
    hashmap_destroy(&aliased);
    hashmap_destroy(&defs);

    return moved;
}

void ir_opt_motion(struct ir_unit *ir)
{
    struct ir_node *it = ir->fn_decls;

    while (it) {
        ir_opt_motion_fn_decl(it->ir);
        it = it->next;
    }
}
