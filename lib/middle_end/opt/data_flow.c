/* data_flow.c - Data flow analysis.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* Removal of computations whose results are never observed.

   1. Unreachable code. Statements not reachable from the entry of
      the function in the CFG, e.g. a branch whose condition was
      folded to a constant.

   2. Temporaries. The IR generator stores every intermediate result
      to a temporary and copies it right away:

          t5 = a * b                  t1 = a * b
          t1 = t5            -->

      A version used only by the statement which directly follows its
      definition, which in turn is reached only from that definition,
      is computed in place of the use.

          t4 = t3 < 333               if t3 < 333 goto L1
          if t4 != 0 goto L1  -->

   3. Dead definitions. A version which is not used by any statement
      with an observable effect, directly or through other versions,
      is not computed at all. A declaration whose symbol is no longer
      mentioned is removed too.

   4. Jumps. Jumps to jumps go straight to the final target, and
      jumps to the next statement are removed.

   SSA makes the "used by" relation a lookup: each use names the
   version it reads, and each version has exactly one definition.

   Back ends keep one storage slot per symbol and ignore phi nodes, so
   symbols which may be accessed through a pointer, and symbols with
   uses which SSA does not track, are never touched.

   \pre Computed CFG, dominator tree and SSA form (ir_ssa_build()).
        Without SSA nothing is done.

   CFG, dominator tree and SSA form are recomputed afterwards, if
   anything was removed. */

#include "middle_end/opt/opt.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ssa.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "util/hashmap.h"
#include "util/vector.h"
#include <assert.h>

/* Key:   (symbol, version).
   Value: defining statement, store or phi node. */
static hashmap_t defs;
/* Key:   (symbol, version).
   Value: number of uses. */
static hashmap_t uses;
/* Key:   symbol index of a variable whose definitions may be removed.
   Value: unused. */
static hashmap_t removable;
/* Key:   symbol index of a scalar `int` variable.
   Value: unused. */
static hashmap_t ints;
/* Key:   statement.
   Value: unused. */
static hashmap_t live;

/* Was anything removed? */
static bool      changed;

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

static struct ir_node *stmt_remove(struct ir_fn_decl *decl, struct ir_node *ir)
{
    changed = 1;

    /* The removed statement no longer refers to its target. */
    switch (ir->type) {
    case IR_JUMP: {
        struct ir_jump *jmp = ir->ir;
        jump_unref(jmp->target, ir);
        break;
    }
    case IR_COND: {
        struct ir_cond *cond = ir->ir;
        jump_unref(cond->target, ir);
        break;
    }
    default:
        break;
    }

    if (ir->next) {
        ir_jumps_retarget(ir, ir->next);
    }

    return ir_stmt_remove(decl, ir);
}

static uint64_t ver_key(uint64_t sym_idx, uint64_t ssa_idx)
{
    assert(sym_idx <= UINT32_MAX);
    assert(ssa_idx <  UINT32_MAX);

    return (sym_idx << 32) | ssa_idx;
}

/**********************************************
 **           Expression walkers             **
 **********************************************/
typedef void (*sym_fn_t)(struct ir_sym *sym, void *arg);

static void expr_syms(struct ir_node *ir, sym_fn_t fn, void *arg)
{
    if (!ir) {
        return;
    }

    switch (ir->type) {
    case IR_SYM:
        fn(ir->ir, arg);
        break;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        expr_syms(bin->lhs, fn, arg);
        expr_syms(bin->rhs, fn, arg);
        break;
    }
    case IR_FN_CALL: {
        struct ir_fn_call *call = ir->ir;
        for (struct ir_node *arg_ = call->args; arg_; arg_ = arg_->next) {
            expr_syms(arg_, fn, arg);
        }
        break;
    }
    default:
        break;
    }
}

/* Every symbol occurrence of a statement, which reads a value. */
static void stmt_used_syms(struct ir_node *ir, sym_fn_t fn, void *arg)
{
    switch (ir->type) {
    case IR_STORE: {
        struct ir_store *store = ir->ir;
        struct ir_sym   *dst   = store->idx->ir;

        expr_syms(store->body, fn, arg);

        /* `*p = x` reads `p`. */
        if (dst->deref) {
            fn(dst, arg);
        }
        break;
    }
    case IR_COND:
        expr_syms(((struct ir_cond *) ir->ir)->cond, fn, arg);
        break;
    case IR_RET:
        expr_syms(((struct ir_ret *) ir->ir)->body, fn, arg);
        break;
    case IR_FN_CALL:
        expr_syms(ir, fn, arg);
        break;
    default:
        break;
    }
}

/**********************************************
 **          Removable symbols               **
 **********************************************/
static void removable_add(struct ir_node *ir)
{
    /* Arrays are accessed by address. */
    if (ir->type != IR_ALLOCA) {
        return;
    }

    struct ir_alloca *alloca = ir->ir;

    hashmap_put(&removable, alloca->idx, 1);

    if (alloca->dt == D_T_INT && alloca->ptr_depth == 0) {
        hashmap_put(&ints, alloca->idx, 1);
    }
}

static void removable_drop(struct ir_sym *sym, unused void *arg)
{
    /* Accessed through memory, or read in a way SSA does not see. */
    if (sym->deref || sym->addr_of || sym->ssa_idx == IR_NO_SSA_IDX) {
        hashmap_remove(&removable, sym->idx);
    }
}

static void removable_collect(struct ir_fn_decl *decl)
{
    hashmap_reset_mixed(&removable, 256);
    hashmap_reset_mixed(&ints, 256);

    for (struct ir_node *it = decl->args; it; it = it->next) {
        removable_add(it);
    }

    for (struct ir_node *it = decl->body; it; it = it->next) {
        removable_add(it);
    }

    for (struct ir_node *it = decl->body; it; it = it->next) {
        stmt_used_syms(it, removable_drop, NULL);

        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;
            removable_drop(store->idx->ir, NULL);
        }
    }
}

/* Evaluation has no effect besides producing a value. Division may
   trap, so it is not removed unless the divisor is known. */
static bool expr_pure(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM:
    case IR_SYM:
    case IR_STRING:
        return 1;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        if (bin->op == TOK_SLASH || bin->op == TOK_MOD) {
            struct ir_imm *imm = bin->rhs->ir;

            if (bin->rhs->type != IR_IMM ||
                imm->type != IMM_INT ||
                imm->imm.__int == 0 ||
                imm->imm.__int == -1) {
                return 0;
            }
        }

        return expr_pure(bin->lhs) && expr_pure(bin->rhs);
    }
    default:
        return 0;
    }
}

/* Store whose only effect is to define a version of a symbol. */
static bool store_removable(struct ir_node *ir)
{
    if (ir->type != IR_STORE) {
        return 0;
    }

    struct ir_store *store = ir->ir;
    struct ir_sym   *dst   = store->idx->ir;

    return hashmap_has(&removable, dst->idx) && expr_pure(store->body);
}

/**********************************************
 **           Definitions and uses           **
 **********************************************/
static void use_count(struct ir_sym *sym, unused void *arg)
{
    bool     ok  = 0;
    uint64_t key = 0;
    uint64_t cnt = 0;

    if (sym->ssa_idx == IR_NO_SSA_IDX) {
        return;
    }

    key = ver_key(sym->idx, sym->ssa_idx);
    cnt = hashmap_get(&uses, key, &ok);
    hashmap_put(&uses, key, ok ? cnt + 1 : 1);
}

static void defs_collect(struct ir_fn_decl *decl)
{
    hashmap_reset_mixed(&defs, 256);

    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;
            struct ir_sym   *dst   = store->idx->ir;

            if (!dst->deref && dst->ssa_idx != IR_NO_SSA_IDX) {
                hashmap_put(&defs, ver_key(dst->idx, dst->ssa_idx), (uint64_t) it);
            }
        }

        if (it->type == IR_PHI) {
            struct ir_phi *phi = it->ir;

            if (phi->ssa_idx != IR_NO_SSA_IDX) {
                hashmap_put(&defs, ver_key(phi->sym_idx, phi->ssa_idx), (uint64_t) it);
            }
        }
    }
}

static void phi_args(struct ir_phi *phi, sym_fn_t fn, void *arg)
{
    for (uint64_t i = 0; i < phi->args_count; ++i) {
        struct ir_sym sym = {
            .idx     = phi->sym_idx,
            .ssa_idx = phi->args[i].ssa_idx
        };
        fn(&sym, arg);
    }
}

/**********************************************
 **                Liveness                  **
 **********************************************/
static void live_mark(struct ir_node *ir, ir_vector_t *w)
{
    if (!ir || hashmap_has(&live, (uint64_t) ir)) {
        return;
    }

    hashmap_put(&live, (uint64_t) ir, 1);
    vector_push_back(*w, ir);
}

static void live_mark_def(struct ir_sym *sym, void *w)
{
    bool     ok   = 0;
    uint64_t addr = 0;

    if (sym->ssa_idx == IR_NO_SSA_IDX) {
        return;
    }

    addr = hashmap_get(&defs, ver_key(sym->idx, sym->ssa_idx), &ok);

    if (ok) {
        live_mark((struct ir_node *) addr, w);
    }
}

/* A statement is live if it has an effect besides defining a version
   (the roots), or if it defines a version read by a live statement.
   Phi nodes are live in the same way, which matters: SSA construction
   places them at every join point of a symbol assigned in a loop,
   whether the merged value is read later or not.

   \pre defs_collect() */
static void live_compute(struct ir_fn_decl *decl)
{
    ir_vector_t w = {0};

    hashmap_reset_mixed(&live, 256);

    for (struct ir_node *it = decl->body; it; it = it->next) {
        switch (it->type) {
        case IR_PHI:
        case IR_ALLOCA:
        case IR_ALLOCA_ARRAY:
            break;
        default:
            if (!store_removable(it))
                live_mark(it, &w);
            break;
        }
    }

    while (w.count > 0) {
        struct ir_node *n = vector_back(w);
        vector_pop_back(w);

        if (n->type == IR_PHI) {
            phi_args(n->ir, live_mark_def, &w);
        } else {
            stmt_used_syms(n, live_mark_def, &w);
        }
    }

    vector_free(w);
}

/* Count reads of each version by live statements. Reads by dead ones
   do not matter, they are removed anyway.

   \pre live_compute() */
static void uses_collect(struct ir_fn_decl *decl)
{
    hashmap_reset_mixed(&uses, 256);

    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (!hashmap_has(&live, (uint64_t) it)) {
            continue;
        }

        if (it->type == IR_PHI) {
            phi_args(it->ir, use_count, NULL);
        } else {
            stmt_used_syms(it, use_count, NULL);
        }
    }
}

static uint64_t uses_of(struct ir_sym *sym)
{
    if (sym->ssa_idx == IR_NO_SSA_IDX) {
        return UINT64_MAX;
    }

    bool     ok  = 0;
    uint64_t cnt = hashmap_get(&uses, ver_key(sym->idx, sym->ssa_idx), &ok);

    return ok ? cnt : 0;
}

/**********************************************
 **           1. Unreachable code            **
 **********************************************/
static void reachable_mark(struct ir_node *entry, hashmap_t *seen)
{
    ir_vector_t w = {0};

    hashmap_put(seen, (uint64_t) entry, 1);
    vector_push_back(w, entry);

    while (w.count > 0) {
        struct ir_node *n = vector_back(w);
        vector_pop_back(w);

        vector_foreach(n->cfg.succs, i) {
            struct ir_node *s = vector_at(n->cfg.succs, i);

            if (!hashmap_has(seen, (uint64_t) s)) {
                hashmap_put(seen, (uint64_t) s, 1);
                vector_push_back(w, s);
            }
        }
    }

    vector_free(w);
}

static void unreachable_remove(struct ir_fn_decl *decl)
{
    hashmap_t       seen = {0};
    struct ir_node *it   = decl->body;

    if (!it) {
        return;
    }

    hashmap_reset_mixed(&seen, 256);
    reachable_mark(decl->body, &seen);

    while (it) {
        struct ir_node *next = it->next;

        /* Declarations may be referred from reachable code (e.g.
           after reordering). A return is kept, so that the
           function never ends without one. */
        if (!hashmap_has(&seen, (uint64_t) it) &&
            it->type != IR_ALLOCA &&
            it->type != IR_ALLOCA_ARRAY &&
            it->type != IR_RET) {
            stmt_remove(decl, it);
        }

        it = next;
    }

    hashmap_destroy(&seen);
}

/**********************************************
 **        2. Temporaries forwarding         **
 **********************************************/
/* A store converts the value to the type of its destination, so a
   value is forwarded only from a temporary of the same type. Integers
   are the case which matters, everything else is left as is. */
static bool int_valued(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM:
        return ((struct ir_imm *) ir->ir)->type == IMM_INT;
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;
        return !sym->deref && !sym->addr_of && hashmap_has(&ints, sym->idx);
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        return int_valued(bin->lhs) && int_valued(bin->rhs);
    }
    default:
        return 0;
    }
}

/* The statement which directly follows `def` in execution, if it is
   reached from `def` only. Declarations in between do nothing. */
static struct ir_node *only_successor(struct ir_node *def)
{
    struct ir_node *it = def;

    do {
        if (it->cfg.succs.count != 1) {
            return NULL;
        }

        it = vector_at(it->cfg.succs, 0);

        if (it->cfg.preds.count != 1) {
            return NULL;
        }
    } while (it->type == IR_ALLOCA);

    return it->type == IR_PHI ? NULL : it;
}

static bool is_version(struct ir_node *ir, struct ir_sym *of)
{
    if (!ir || ir->type != IR_SYM) {
        return 0;
    }

    struct ir_sym *sym = ir->ir;

    return !sym->deref && !sym->addr_of &&
           sym->idx == of->idx && sym->ssa_idx == of->ssa_idx;
}

/* Try to put `value` in place of the single use of `def` in `use`.
   Operands of binary operators and conditions can only be symbols
   and immediates. */
static bool forward_into(
    struct ir_node *use,
    struct ir_sym  *def,
    struct ir_node *value
) {
    bool             leaf  = value->type == IR_SYM || value->type == IR_IMM;
    struct ir_node **slots[2] = {0};

    switch (use->type) {
    case IR_STORE: {
        struct ir_store *store = use->ir;

        if (((struct ir_sym *) store->idx->ir)->deref) {
            return 0;
        }

        /* Plain copy, any value fits. */
        if (is_version(store->body, def)) {
            ir_node_cleanup(store->body);
            store->body = value;
            return 1;
        }

        if (leaf && store->body->type == IR_BIN) {
            struct ir_bin *bin = store->body->ir;
            slots[0] = &bin->lhs;
            slots[1] = &bin->rhs;
        }
        break;
    }
    case IR_RET: {
        struct ir_ret *ret = use->ir;

        if (leaf && is_version(ret->body, def)) {
            ir_node_cleanup(ret->body);
            ret->body = value;
            return 1;
        }
        break;
    }
    case IR_COND: {
        struct ir_cond *cond = use->ir;
        struct ir_bin  *bin  = cond->cond->ir;

        /* `if x != 0` where `x` holds a comparison is the comparison
           itself. */
        if (value->type == IR_BIN &&
            bin->op == TOK_NEQ &&
            is_version(bin->lhs, def) &&
            bin->rhs->type == IR_IMM &&
            ((struct ir_imm *) bin->rhs->ir)->type == IMM_INT &&
            ((struct ir_imm *) bin->rhs->ir)->imm.__int == 0) {
            struct ir_bin *cmp = value->ir;

            switch (cmp->op) {
            case TOK_EQ: case TOK_NEQ:
            case TOK_LT: case TOK_LE:
            case TOK_GT: case TOK_GE:
                ir_node_cleanup(cond->cond);
                cond->cond = value;
                return 1;
            default:
                break;
            }
        }

        if (leaf) {
            slots[0] = &bin->lhs;
            slots[1] = &bin->rhs;
        }
        break;
    }
    default:
        break;
    }

    for (int i = 0; i < 2; ++i) {
        if (slots[i] && is_version(*slots[i], def)) {
            ir_node_cleanup(*slots[i]);
            *slots[i] = value;
            return 1;
        }
    }

    return 0;
}

static struct ir_node *placeholder()
{
    return ir_imm_int_init(0);
}

static bool forward(struct ir_fn_decl *decl)
{
    bool            changed = 0;
    struct ir_node *it      = decl->body;

    defs_collect(decl);
    live_compute(decl);
    uses_collect(decl);

    while (it) {
        struct ir_node  *next  = it->next;
        struct ir_store *store = NULL;
        struct ir_sym   *dst   = NULL;
        struct ir_node  *use   = NULL;

        if (!store_removable(it)) {
            goto next;
        }

        store = it->ir;
        dst   = store->idx->ir;

        if (uses_of(dst) != 1 ||
            !hashmap_has(&ints, dst->idx) ||
            !int_valued(store->body)) {
            goto next;
        }

        use = only_successor(it);

        /* Only reads by live statements are counted, so the single
           counted read is in `use` only if `use` is live. */
        if (!use || !hashmap_has(&live, (uint64_t) use)) {
            goto next;
        }

        /* The value moves to `use`; `it` defines a version nobody
           reads now and is removed. */
        if (forward_into(use, dst, store->body)) {
            store->body = placeholder();
            stmt_remove(decl, it);
            changed = 1;
            /* Use counts and CFG neighbours of `use` are not valid
               any more. Remaining opportunities are taken by the
               next round of the pipeline. */
            next = use->next;
        }

    next:
        it = next;
    }

    return changed;
}

/**********************************************
 **          3. Dead definitions             **
 **********************************************/
static void referenced_add(struct ir_sym *sym, void *map)
{
    hashmap_put(map, sym->idx, 1);
}

static void dead_remove(struct ir_fn_decl *decl)
{
    hashmap_t       referenced = {0};
    struct ir_node *it         = NULL;

    defs_collect(decl);
    live_compute(decl);

    /* Dead stores and phi nodes. */
    it = decl->body;
    while (it) {
        struct ir_node *next = it->next;

        if ((it->type == IR_PHI || it->type == IR_STORE) &&
            !hashmap_has(&live, (uint64_t) it)) {
            stmt_remove(decl, it);
        }

        it = next;
    }

    /* Declarations of symbols nobody mentions any more. */
    hashmap_reset_mixed(&referenced, 256);

    for (it = decl->body; it; it = it->next) {
        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;
            hashmap_put(&referenced, ((struct ir_sym *) store->idx->ir)->idx, 1);
        }

        if (it->type == IR_PHI) {
            hashmap_put(&referenced, ((struct ir_phi *) it->ir)->sym_idx, 1);
        }

        stmt_used_syms(it, referenced_add, &referenced);
    }

    it = decl->body;
    while (it) {
        struct ir_node *next = it->next;

        if (it->type == IR_ALLOCA) {
            struct ir_alloca *alloca = it->ir;

            if (hashmap_has(&removable, alloca->idx) &&
                !hashmap_has(&referenced, alloca->idx)) {
                stmt_remove(decl, it);
            }
        }

        /* An array is accessed only through its symbol, so nobody
           can reach an array whose symbol is not mentioned. */
        else if (it->type == IR_ALLOCA_ARRAY) {
            struct ir_alloca_array *alloca = it->ir;

            if (!hashmap_has(&referenced, alloca->idx)) {
                stmt_remove(decl, it);
            }
        }

        it = next;
    }

    hashmap_destroy(&referenced);
}

/**********************************************
 **                4. Jumps                  **
 **********************************************/
static struct ir_node *real_next(struct ir_node *ir)
{
    struct ir_node *it = ir->next;

    while (it && it->type == IR_PHI) {
        it = it->next;
    }

    return it;
}

/* Final target of a chain of unconditional jumps. */
static struct ir_node *jump_chain_end(struct ir_node *target)
{
    /* Bounded, `L: jmp L` is a legal infinite loop. */
    for (int i = 0; i < 64 && target->type == IR_JUMP; ++i) {
        struct ir_jump *jump = target->ir;

        if (jump->target == target) {
            break;
        }

        target = jump->target;
    }

    return target;
}

/*      jmp L1                       jmp L2
        ...                          ...
    L1: jmp L2           -->     L1: jmp L2

        jmp L1                       (falls through)
    L1: ...              -->     L1: ...

   The same for conditions, which are removed when both outcomes lead
   to the next statement. */
static void jumps_simplify(struct ir_fn_decl *decl)
{
    struct ir_node *it = decl->body;

    while (it) {
        struct ir_node *next = it->next;

        if (it->type == IR_JUMP) {
            struct ir_jump *jump = it->ir;
            struct ir_node *to   = jump_chain_end(jump->target);

            if (to != jump->target) {
                jump_unref(jump->target, it);
                vector_push_back(to->jump_refs, it);
                jump->target = to;
                jump->idx    = to->instr_idx;
                changed      = 1;
            }

            if (jump->target == real_next(it)) {
                stmt_remove(decl, it);
            }
        } else if (it->type == IR_COND) {
            struct ir_cond *cond = it->ir;
            struct ir_node *to   = jump_chain_end(cond->target);

            if (to != cond->target) {
                jump_unref(cond->target, it);
                vector_push_back(to->jump_refs, it);
                cond->target     = to;
                cond->goto_label = to->instr_idx;
                changed          = 1;
            }

            if (cond->target == real_next(it) && expr_pure(cond->cond)) {
                stmt_remove(decl, it);
            }
        }

        it = next;
    }
}

/**********************************************
 **                 Driver                   **
 **********************************************/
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

static void ir_opt_data_flow_fn_decl(struct ir_fn_decl *decl)
{
    if (!ssa_computed(decl)) {
        return;
    }

    unreachable_remove(decl);
    removable_collect(decl);
    forward(decl);
    dead_remove(decl);
    jumps_simplify(decl);
}

void ir_opt_data_flow(struct ir_unit *ir)
{
    struct ir_node *it = ir->fn_decls;

    while (it) {
        changed = 0;
        ir_opt_data_flow_fn_decl(it->ir);
        if (changed) {
            ir_ssa_rebuild_fn(it->ir);
        }
        it = it->next;
    }

    hashmap_destroy(&defs);
    hashmap_destroy(&uses);
    hashmap_destroy(&removable);
    hashmap_destroy(&ints);
    hashmap_destroy(&live);
}

/*
I'm always goin thru the model
Get defiled, to make it
Pullin out bottles of faces
You gotta have it, to fake it
And every line that I crossed
I've always learned to embrace it
So burning bodies in basements
And seein death on their faces
*/
