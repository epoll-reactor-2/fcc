/* fold.c - Constant folding.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/ir/type.h"
#include "middle_end/opt/opt.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "util/hashmap.h"
#include <assert.h>
#include <limits.h>

/* Key:   (symbol, version), see const_key().
   Value: int32_t constant. */
static hashmap_t consts;
/* Key:   symbol index of a tracked variable.
   Value: unused. */
static hashmap_t tracked;
/* Is SSA form computed for the function being folded? */
static bool      ssa;
/* Was control flow changed by folding a condition? */
static bool      cfg_changed;

/**********************************************
 **             Constants mapping            **
 **********************************************/
static uint64_t const_key(struct ir_sym *sym)
{
    /* Without SSA every symbol has the single version IR_NO_SSA_IDX,
       which is the same as UINT32_MAX after truncation. Versions are
       small counters, never reaching that value. */
    assert(sym->idx     <= UINT32_MAX);
    assert(sym->ssa_idx <  UINT32_MAX || sym->ssa_idx == IR_NO_SSA_IDX);

    return (sym->idx << 32) | (sym->ssa_idx & UINT32_MAX);
}

/* Can a fact about this symbol occurrence be stored or used at all? */
static bool sym_tracked(struct ir_sym *sym)
{
    /* Value is read or written through memory, not the symbol. */
    if (sym->deref || sym->addr_of)
        return 0;

    /* With SSA computed, an occurrence without a version is either
       a parameter, a use of an uninitialized variable, or code
       unreachable from the entry. Its value is unknown. */
    if (ssa && sym->ssa_idx == IR_NO_SSA_IDX)
        return 0;

    return hashmap_has(&tracked, sym->idx);
}

static void const_put(struct ir_sym *sym, int32_t value)
{
    hashmap_put(&consts, const_key(sym), (uint64_t) (uint32_t) value);
}

static void const_forget(struct ir_sym *sym)
{
    hashmap_remove(&consts, const_key(sym));
}

static bool const_get(struct ir_sym *sym, int32_t *value)
{
    bool     ok  = 0;
    uint64_t got = 0;

    if (!sym_tracked(sym))
        return 0;

    got = hashmap_get(&consts, const_key(sym), &ok);
    if (ok)
        *value = (int32_t) (uint32_t) got;

    return ok;
}

/**********************************************
 **         Tracked symbols collection       **
 **********************************************/
static void tracked_add_alloca(struct ir_node *ir)
{
    if (ir->type != IR_ALLOCA)
        return;

    struct ir_alloca *alloca = ir->ir;

    if (alloca->dt == D_T_INT && alloca->ptr_depth == 0)
        hashmap_put(&tracked, alloca->idx, 1);
}

static void aliased_remove_expr(struct ir_node *ir)
{
    if (!ir)
        return;

    switch (ir->type) {
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;

        if (sym->deref || sym->addr_of)
            hashmap_remove(&tracked, sym->idx);
        break;
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        aliased_remove_expr(bin->lhs);
        aliased_remove_expr(bin->rhs);
        break;
    }
    case IR_STORE: {
        struct ir_store *store = ir->ir;
        aliased_remove_expr(store->idx);
        aliased_remove_expr(store->body);
        break;
    }
    case IR_RET: {
        struct ir_ret *ret = ir->ir;
        aliased_remove_expr(ret->body);
        break;
    }
    case IR_COND: {
        struct ir_cond *cond = ir->ir;
        aliased_remove_expr(cond->cond);
        break;
    }
    case IR_FN_CALL: {
        struct ir_fn_call *call = ir->ir;
        struct ir_node    *arg  = call->args;

        while (arg) {
            aliased_remove_expr(arg);
            arg = arg->next;
        }
        break;
    }
    default:
        break;
    }
}

static void tracked_collect(struct ir_fn_decl *decl)
{
    struct ir_node *it = NULL;

    hashmap_reset(&tracked, 256);

    for (it = decl->args; it; it = it->next)
        tracked_add_alloca(it);

    for (it = decl->body; it; it = it->next)
        tracked_add_alloca(it);

    /* A variable whose address is taken anywhere in the function may
       be changed by a store through a pointer, which is not visible
       as a definition of that variable. */
    for (it = decl->body; it; it = it->next)
        aliased_remove_expr(it);
}

static bool ssa_computed(struct ir_fn_decl *decl)
{
    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_PHI)
            return 1;

        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;
            struct ir_sym   *sym   = store->idx->ir;

            if (sym->ssa_idx != IR_NO_SSA_IDX)
                return 1;
        }
    }

    return 0;
}

/**********************************************
 **                Folding                   **
 **********************************************/
/* Compute `l op r` as the target does. Operations which can trap or
   whose result depends on the target are left alone. */
static bool compute_int(enum token_type op, int32_t l, int32_t r, int32_t *out)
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
    /* Two's complement wrap around, as the target does. */
    case TOK_PLUS:    *out = (int32_t) (ul + ur); return 1;
    case TOK_MINUS:   *out = (int32_t) (ul - ur); return 1;
    case TOK_STAR:    *out = (int32_t) (ul * ur); return 1;
    case TOK_SHL:
    case TOK_SHR:
        if (r < 0 || r > 31)
            return 0;
        *out = op == TOK_SHL
            ? (int32_t) (ul << r)
            : l >> r;
        return 1;
    case TOK_SLASH:
    case TOK_MOD:
        /* Division by zero must still happen at run time. */
        if (r == 0 || (l == INT32_MIN && r == -1))
            return 0;
        *out = op == TOK_SLASH ? l / r : l % r;
        return 1;
    default:
        return 0;
    }
}

static bool imm_int(struct ir_node *ir, int32_t *value)
{
    if (ir->type != IR_IMM)
        return 0;

    struct ir_imm *imm = ir->ir;

    if (imm->type != IMM_INT)
        return 0;

    *value = imm->imm.__int;
    return 1;
}

static void replace_with_imm(struct ir_node **slot, int32_t value)
{
    struct ir_node *imm  = ir_imm_int_init(value);
    struct ir_imm  *data = imm->ir;

    /* The type pass may already be done, keep the result typed
       the way it would make it. */
    data->type_info.dt    = D_T_INT;
    data->type_info.bytes = ir_type_size(D_T_INT);

    imm->instr_idx = (*slot)->instr_idx;

    ir_node_cleanup(*slot);
    *slot = imm;
}

/* Replace known symbols with their values and evaluate the
   operators whose operands became immediates. */
static void fold_expr(struct ir_node **slot)
{
    struct ir_node *ir = *slot;
    int32_t         l  = 0;
    int32_t         r  = 0;
    int32_t         v  = 0;

    switch (ir->type) {
    case IR_SYM:
        if (const_get(ir->ir, &v))
            replace_with_imm(slot, v);
        break;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        fold_expr(&bin->lhs);
        fold_expr(&bin->rhs);

        if (imm_int(bin->lhs, &l) &&
            imm_int(bin->rhs, &r) &&
            compute_int(bin->op, l, r, &v))
            replace_with_imm(slot, v);
        break;
    }
    default:
        break;
    }
}

static void fold_store(struct ir_store *store)
{
    struct ir_sym *dst = store->idx->ir;
    int32_t        v   = 0;

    /* The right hand side is read before the destination is written. */
    fold_expr(&store->body);

    /* Store through a pointer: the pointer itself is unchanged. */
    if (dst->deref)
        return;

    if (sym_tracked(dst) && imm_int(store->body, &v))
        const_put(dst, v);
    else
        /* Only relevant without SSA: next uses of the symbol
           see a value different from the one known before. */
        const_forget(dst);
}

static void fold_ret(struct ir_ret *ret)
{
    if (ret->body)
        fold_expr(&ret->body);
}

static bool value_of(struct ir_node *ir, int32_t *value)
{
    if (imm_int(ir, value))
        return 1;

    return ir->type == IR_SYM && const_get(ir->ir, value);
}

/* A condition with known outcome is either always taken, and becomes
   a jump, or never taken, and disappears. The code which became
   unreachable is removed by data flow optimization.

   Returns the statement which is now in place of `ir`, or NULL. */
static struct ir_node *fold_cond(struct ir_fn_decl *decl, struct ir_node *ir)
{
    struct ir_cond *cond = ir->ir;
    struct ir_bin  *bin  = cond->cond->ir;
    int32_t         l    = 0;
    int32_t         r    = 0;
    int32_t         v    = 0;

    /* Conditions require a binary operator, so operands are not
       replaced one by one, only the outcome is used. */
    if (!value_of(bin->lhs, &l) ||
        !value_of(bin->rhs, &r) ||
        !compute_int(bin->op, l, r, &v))
        return ir;

    if (v) {
        struct ir_node *jump = ir_jump_init(cond->goto_label);

        ((struct ir_jump *) jump->ir)->target = cond->target;
        ir_stmt_replace(decl, ir, jump);
        cfg_changed = 1;
        return jump;
    }

    ir_stmt_remove(decl, ir);
    cfg_changed = 1;
    return NULL;
}

static struct ir_node *fold_stmt(struct ir_fn_decl *decl, struct ir_node *ir)
{
    switch (ir->type) {
    case IR_STORE:
        fold_store(ir->ir);
        break;
    case IR_RET:
        fold_ret(ir->ir);
        break;
    case IR_COND:
        return fold_cond(decl, ir);
    default:
        /* Calls and the rest are left as is. Phi nodes are
           definitions whose value is not known, which is the same
           as having no fact about the version they define. */
        break;
    }

    return ir;
}

/**********************************************
 **            Basic blocks                  **
 **********************************************/
static void collect_jump_targets(struct ir_fn_decl *decl, hashmap_t *targets)
{
    struct ir_node *it = decl->body;

    while (it) {
        struct ir_node *target = NULL;

        switch (it->type) {
        case IR_JUMP:
            target = ((struct ir_jump *) it->ir)->target;
            break;
        case IR_COND:
            target = ((struct ir_cond *) it->ir)->target;
            break;
        default:
            break;
        }

        if (target && target->instr_idx != IR_NO_INSTR_IDX) {
            hashmap_put(targets, target->instr_idx, 1);
        }
        it = it->next;
    }
}

static bool is_block_leader(
    struct ir_node *it,
    struct ir_node *prev,
    struct ir_node *body,
    hashmap_t      *jump_targets
) {
    if (it == body) {
        return 1;
    }
    if (it->instr_idx != IR_NO_INSTR_IDX && hashmap_has(jump_targets, it->instr_idx)) {
        return 1;
    }
    if (prev && (prev->type == IR_JUMP || prev->type == IR_COND)) {
        return 1;
    }
    return 0;
}

static void ir_opt_fold_fn_decl(struct ir_fn_decl *decl)
{
    struct ir_node *it   = decl->body;
    struct ir_node *prev = NULL;
    hashmap_t jump_targets = {0};

    ssa = ssa_computed(decl);
    tracked_collect(decl);
    hashmap_reset(&consts, 256);

    hashmap_init(&jump_targets, 256);
    collect_jump_targets(decl, &jump_targets);

    while (it) {
        struct ir_node *next = it->next;

        /* Without SSA, facts are valid only inside a single basic
           block, hence they are dropped _before_ the first statement
           of a new one. With SSA, a fact about a version is valid
           wherever that version is used. */
        if (!ssa && is_block_leader(it, prev, decl->body, &jump_targets))
            hashmap_reset(&consts, 256);

        it = fold_stmt(decl, it);

        /* A removed condition falls through to the next statement,
           which therefore continues the same block. */
        if (it)
            prev = it;

        it = next;
    }

    hashmap_destroy(&jump_targets);
}

void ir_opt_fold(struct ir_unit *ir)
{
    struct ir_node *it = ir->fn_decls;

    cfg_changed = 0;

    while (it) {
        ir_opt_fold_fn_decl(it->ir);
        it = it->next;
    }

    hashmap_destroy(&consts);
    hashmap_destroy(&tracked);

    if (cfg_changed)
        ir_ssa_restore(ir);
}
