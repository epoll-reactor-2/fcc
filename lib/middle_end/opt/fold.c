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
#include "middle_end/opt/local_array.h"
#include "middle_end/opt/loop_eval.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "util/hashmap.h"
#include <assert.h>
#include <limits.h>

/* Key:   (symbol, version), see const_key().
   Value: int32_t constant, or bits of a float one. */
static hashmap_t consts;
/* Key:   symbol index of a tracked variable.
   Value: its type, `int` or `float`. */
static hashmap_t tracked;
/* Is SSA form computed for the function being folded? */
static bool      ssa;
/* Was control flow changed by folding a condition? */
static bool      cfg_changed;

/* Local arrays, see "Local arrays" below.

   Key:   (pointer, version), see const_key().
   Value: index of the element it points to. */
static hashmap_t addrs;
/* Key:   (array, element index).
   Value: int32_t constant. */
static hashmap_t elems;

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

/* A variable keeps constants of its own type only: a value of the
   other type is converted by the store, which is left to the target. */
static bool sym_tracked_as(struct ir_sym *sym, enum data_type dt)
{
    bool ok = 0;

    return sym_tracked(sym) && hashmap_get(&tracked, sym->idx, &ok) == dt;
}

static uint32_t float_bits(float value)
{
    union {
        float    f;
        uint32_t bits;
    } u = { .f = value };

    return u.bits;
}

static float bits_float(uint32_t bits)
{
    union {
        uint32_t bits;
        float    f;
    } u = { .bits = bits };

    return u.f;
}

static void const_put(struct ir_sym *sym, int32_t value)
{
    hashmap_put(&consts, const_key(sym), (uint64_t) (uint32_t) value);
}

static void const_put_float(struct ir_sym *sym, float value)
{
    hashmap_put(&consts, const_key(sym), float_bits(value));
}

static void const_forget(struct ir_sym *sym)
{
    hashmap_remove(&consts, const_key(sym));
}

static bool const_get(struct ir_sym *sym, int32_t *value)
{
    bool     ok  = 0;
    uint64_t got = 0;

    if (!sym_tracked_as(sym, D_T_INT))
        return 0;

    got = hashmap_get(&consts, const_key(sym), &ok);
    if (ok)
        *value = (int32_t) (uint32_t) got;

    return ok;
}

static bool const_get_float(struct ir_sym *sym, float *value)
{
    bool     ok  = 0;
    uint64_t got = 0;

    if (!sym_tracked_as(sym, D_T_FLOAT))
        return 0;

    got = hashmap_get(&consts, const_key(sym), &ok);
    if (ok)
        *value = bits_float((uint32_t) got);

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

    if ((alloca->dt == D_T_INT || alloca->dt == D_T_FLOAT) && alloca->ptr_depth == 0)
        hashmap_put(&tracked, alloca->idx, alloca->dt);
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

static bool imm_int(struct ir_node *ir, int32_t *value);

/**********************************************
 **              Local arrays                **
 **********************************************/
/* The value of an element of a local array (see local_array.h) is
   known from the stores to it, the same way the value of a scalar
   variable is.

   Element values depend on the order of stores, not on versions, so
   they are valid inside one basic block only. Which element pointer
   version points to is a fact about the version, as for scalars. */

/* Element pointer `sym` points to, if known. */
static bool element_of(struct ir_sym *sym, uint64_t *array, uint64_t *index)
{
    bool     ok  = 0;
    uint64_t got = 0;

    if (sym->addr_of || !local_array_owner(sym->idx, array))
        return 0;

    if (ssa && sym->ssa_idx == IR_NO_SSA_IDX)
        return 0;

    got = hashmap_get(&addrs, const_key(sym), &ok);
    if (ok)
        *index = got;

    return ok;
}

static uint64_t elem_key(uint64_t array, uint64_t index)
{
    assert(array <= UINT32_MAX && index <= UINT32_MAX);
    return (array << 32) | index;
}

/* p = a + i, p = a, p = q */
static void address_record(struct ir_store *store)
{
    struct ir_sym  *dst   = store->idx->ir;
    struct ir_node *index = NULL;
    uint64_t        from  = 0;
    uint64_t        array = 0;
    uint64_t        elem  = 0;
    bool            known = 0;

    if (!local_array_owner(dst->idx, &array))
        return;

    if (ssa && dst->ssa_idx == IR_NO_SSA_IDX)
        return;

    switch (local_array_address(store, &from, &index)) {
    case LOCAL_ADDR_ARRAY:
        /* Out of bounds access is left to happen at run time. */
        known = local_array_element(store, &array, &elem);
        break;
    case LOCAL_ADDR_COPY: {
        struct ir_sym *src = store->body->ir;
        uint64_t       a   = 0;

        known = element_of(src, &a, &elem);
        break;
    }
    default:
        break;
    }

    if (known)
        hashmap_put(&addrs, const_key(dst), elem);
    else
        hashmap_remove(&addrs, const_key(dst));
}

/* *p = x */
static void element_store(struct ir_store *store)
{
    struct ir_sym *dst   = store->idx->ir;
    uint64_t       array = 0;
    uint64_t       index = 0;
    int32_t        v     = 0;

    if (!local_array_owner(dst->idx, &array))
        return;

    if (!element_of(dst, &array, &index)) {
        /* Some element of the array changes. */
        hashmap_foreach(&elems, key, val) {
            (void) val;
            if ((key >> 32) == array)
                hashmap_remove(&elems, key);
        }
        return;
    }

    if (imm_int(store->body, &v))
        hashmap_put(&elems, elem_key(array, index), (uint64_t) (uint32_t) v);
    else
        hashmap_remove(&elems, elem_key(array, index));
}

/* *p */
static bool element_load(struct ir_sym *sym, int32_t *value)
{
    bool     ok    = 0;
    uint64_t array = 0;
    uint64_t index = 0;
    uint64_t got   = 0;

    if (!sym->deref || !element_of(sym, &array, &index))
        return 0;

    got = hashmap_get(&elems, elem_key(array, index), &ok);
    if (ok)
        *value = (int32_t) (uint32_t) got;

    return ok;
}

/* Evaluation has no effect besides producing a value. */
static bool expr_pure(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM:
    case IR_SYM:
        return 1;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        int32_t        r   = 0;

        if ((bin->op == TOK_SLASH || bin->op == TOK_MOD) &&
            (!imm_int(bin->rhs, &r) || r == 0 || r == -1))
            return 0;

        return expr_pure(bin->lhs) && expr_pure(bin->rhs);
    }
    default:
        return 0;
    }
}

/* Stores into a local array which is never read are not observable.
   This is the case once every load from it is folded. Pointer
   computations and the declaration left unused after that are
   removed by data flow optimization. */
static void arrays_dead_stores_remove(struct ir_fn_decl *decl)
{
    struct ir_node *it = decl->body;

    /* Loads might be folded just now. */
    local_arrays_collect(decl);

    while (it) {
        struct ir_node *next  = it->next;
        uint64_t        array = 0;

        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;
            struct ir_sym   *dst   = store->idx->ir;

            if (dst->deref &&
                local_array_owner(dst->idx, &array) &&
                !local_array_is_read(array) &&
                expr_pure(store->body)) {
                ir_stmt_remove(decl, it);
                cfg_changed = 1;
            }
        }

        it = next;
    }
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

static bool imm_float(struct ir_node *ir, float *value)
{
    if (ir->type != IR_IMM)
        return 0;

    struct ir_imm *imm = ir->ir;

    if (imm->type != IMM_FLOAT)
        return 0;

    *value = imm->imm.__float;
    return 1;
}

static void replace_with(struct ir_node **slot, struct ir_node *imm, enum data_type dt)
{
    struct ir_imm *data = imm->ir;

    /* The type pass may already be done, keep the result typed
       the way it would make it. */
    data->type_info.dt    = dt;
    data->type_info.bytes = ir_type_size(dt);

    imm->instr_idx = (*slot)->instr_idx;

    ir_node_cleanup(*slot);
    *slot = imm;
}

static void replace_with_imm(struct ir_node **slot, int32_t value)
{
    replace_with(slot, ir_imm_int_init(value), D_T_INT);
}

static void replace_with_float(struct ir_node **slot, float value)
{
    replace_with(slot, ir_imm_float_init(value), D_T_FLOAT);
}

/* Replace known symbols with their values and evaluate the
   operators whose operands became immediates.

   Both operands of a floating point operator are of this type (the
   front end inserts no mixed-type arithmetic). Arithmetic gives
   a `float`, comparison gives an `int`. */
static void fold_expr(struct ir_node **slot)
{
    struct ir_node *ir = *slot;
    int32_t         l  = 0;
    int32_t         r  = 0;
    int32_t         v  = 0;
    float           fl = 0;
    float           fr = 0;
    float           fv = 0;

    switch (ir->type) {
    case IR_SYM:
        if (const_get(ir->ir, &v) || element_load(ir->ir, &v))
            replace_with_imm(slot, v);
        else if (const_get_float(ir->ir, &fv))
            replace_with_float(slot, fv);
        break;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        fold_expr(&bin->lhs);
        fold_expr(&bin->rhs);

        if (imm_int(bin->lhs, &l) &&
            imm_int(bin->rhs, &r) &&
            compute_int(bin->op, l, r, &v))
            replace_with_imm(slot, v);
        else if (imm_float(bin->lhs, &fl) && imm_float(bin->rhs, &fr)) {
            if (loop_eval_float_arith(bin->op, fl, fr, &fv))
                replace_with_float(slot, fv);
            else if (loop_eval_float_cmp(bin->op, fl, fr, &v))
                replace_with_imm(slot, v);
        }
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
    float          fv  = 0;

    /* The right hand side is read before the destination is written. */
    fold_expr(&store->body);

    /* Store through a pointer: the pointer itself is unchanged. */
    if (dst->deref) {
        element_store(store);
        return;
    }

    address_record(store);

    if (sym_tracked_as(dst, D_T_INT) && imm_int(store->body, &v))
        const_put(dst, v);
    else if (sym_tracked_as(dst, D_T_FLOAT) && imm_float(store->body, &fv))
        const_put_float(dst, fv);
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

    return ir->type == IR_SYM &&
           (const_get(ir->ir, value) || element_load(ir->ir, value));
}

static bool float_value_of(struct ir_node *ir, float *value)
{
    if (imm_float(ir, value))
        return 1;

    return ir->type == IR_SYM && const_get_float(ir->ir, value);
}

/* Outcome of a condition, if both of its operands are known. */
static bool cond_value(struct ir_bin *bin, int32_t *value)
{
    int32_t l  = 0;
    int32_t r  = 0;
    float   fl = 0;
    float   fr = 0;

    if (value_of(bin->lhs, &l) && value_of(bin->rhs, &r))
        return compute_int(bin->op, l, r, value);

    if (float_value_of(bin->lhs, &fl) && float_value_of(bin->rhs, &fr))
        return loop_eval_float_cmp(bin->op, fl, fr, value);

    return 0;
}

/* An always taken condition guards nothing, so the code after it
   belongs to the block the condition was in:

       C: if c goto B
       J: jmp X
       B: then
       X: ...

   Loops and branches with `else` have a jump in front of X, they
   are left as is. */
static void cond_unnest(struct ir_node *ir)
{
    struct ir_node *j     = ir->next;
    struct ir_node *x     = j && j->type == IR_JUMP ? ((struct ir_jump *) j->ir)->target : NULL;
    uint64_t        depth = ir->meta.block_depth;

    /* Phi nodes of the join point. */
    while (x && x->prev && x->prev->type == IR_PHI)
        x = x->prev;

    if (!x || !x->prev || x->prev->type == IR_JUMP)
        return;

    for (struct ir_node *it = ir; it != x; it = it->next) {
        if (!it || it->meta.block_depth < depth)
            return;
    }

    for (struct ir_node *it = ir; it != x; it = it->next)
        it->meta.block_depth = meta_block_depth_outer(it->meta.block_depth);
}

/* A condition with known outcome is either always taken, and becomes
   a jump, or never taken, and disappears. The code which became
   unreachable is removed by data flow optimization.

   Returns the statement which is now in place of `ir`, or NULL. */
static struct ir_node *fold_cond(struct ir_fn_decl *decl, struct ir_node *ir)
{
    struct ir_cond *cond = ir->ir;
    int32_t         v    = 0;

    /* Conditions require a binary operator, so operands are not
       replaced one by one, only the outcome is used. */
    if (!cond_value(cond->cond->ir, &v))
        return ir;

    if (v) {
        cond_unnest(ir);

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
    local_arrays_collect(decl);
    hashmap_reset(&consts, 256);
    hashmap_reset(&addrs,  256);
    hashmap_reset(&elems,  256);

    hashmap_init(&jump_targets, 256);
    collect_jump_targets(decl, &jump_targets);

    while (it) {
        struct ir_node *next = it->next;

        /* Without SSA, facts are valid only inside a single basic
           block, hence they are dropped _before_ the first statement
           of a new one. With SSA, a fact about a version is valid
           wherever that version is used. */
        if (is_block_leader(it, prev, decl->body, &jump_targets)) {
            if (!ssa) {
                hashmap_reset(&consts, 256);
                hashmap_reset(&addrs,  256);
            }

            /* Array elements are memory, versions do not help. */
            hashmap_reset(&elems, 256);
        }

        it = fold_stmt(decl, it);

        /* A removed condition falls through to the next statement,
           which therefore continues the same block. */
        if (it)
            prev = it;

        it = next;
    }

    hashmap_destroy(&jump_targets);

    arrays_dead_stores_remove(decl);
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
    hashmap_destroy(&addrs);
    hashmap_destroy(&elems);
    local_arrays_cleanup();

    if (cfg_changed)
        ir_ssa_restore(ir);
}
