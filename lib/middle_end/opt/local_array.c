/* local_array.c - Arrays reachable only through their own pointers.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* The IR generator lowers `a[i]` to a pointer computation followed
   by a dereference:

       int * p                         int * p
       p = a + i                       p = a + i
       *p = x          (store)         y = *p + 1    (load)

   An `int` array is local, if every pointer into it is computed as
   `a + i`, `i + a` or `a`, or copied from another such pointer, and
   pointers are only dereferenced: never passed anywhere, stored,
   compared or offset. Nothing else can reach its elements then, so
   the value of an element is known from the stores to it, the same
   way the value of a scalar variable is. */

#include "middle_end/opt/local_array.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "util/hashmap.h"

/* Key:   symbol index of a local array.
   Value: number of elements. */
static hashmap_t arrays;
/* Key:   symbol index of a pointer variable.
   Value: array it points into. */
static hashmap_t pointers;
/* Key:   symbol index of an array with at least one load.
   Value: unused. */
static hashmap_t arrays_read;

/* Owner of a pointer which points into several arrays, or elsewhere. */
#define OWNER_BAD UINT64_MAX

/* Key:   symbol index of a local `int *` variable.
   Value: unused. */
static hashmap_t pointer_vars;
/* Key:   symbol index of an array which escapes.
   Value: unused. */
static hashmap_t escaped;

static bool plain_sym(struct ir_node *ir)
{
    if (!ir || ir->type != IR_SYM)
        return 0;

    struct ir_sym *sym = ir->ir;

    return !sym->deref && !sym->addr_of;
}

static bool array_sym(struct ir_node *ir, uint64_t *array)
{
    if (!plain_sym(ir) || !hashmap_has(&arrays, ((struct ir_sym *) ir->ir)->idx))
        return 0;

    *array = ((struct ir_sym *) ir->ir)->idx;
    return 1;
}

/* Integer immediate or variable. */
static bool index_operand(struct ir_node *ir)
{
    if (ir->type == IR_IMM)
        return ((struct ir_imm *) ir->ir)->type == IMM_INT;

    if (!plain_sym(ir))
        return 0;

    uint64_t idx = ((struct ir_sym *) ir->ir)->idx;

    return !hashmap_has(&arrays, idx) && !hashmap_has(&pointer_vars, idx);
}

bool local_array_owner(uint64_t pointer, uint64_t *array)
{
    bool     ok  = 0;
    uint64_t got = hashmap_get(&pointers, pointer, &ok);

    if (ok)
        *array = got;

    return ok;
}

static void escape(uint64_t array)
{
    if (array != OWNER_BAD)
        hashmap_put(&escaped, array, 1);
}

enum local_array_addr local_array_address(
    struct ir_store *store,
    uint64_t        *from,
    struct ir_node **index
) {
    struct ir_sym  *dst  = store->idx->ir;
    struct ir_node *body = store->body;

    *index = NULL;

    if (dst->deref || dst->addr_of || !hashmap_has(&pointer_vars, dst->idx))
        return LOCAL_ADDR_NONE;

    if (array_sym(body, from))
        return LOCAL_ADDR_ARRAY;

    if (plain_sym(body) && hashmap_has(&pointer_vars, ((struct ir_sym *) body->ir)->idx)) {
        *from = ((struct ir_sym *) body->ir)->idx;
        return LOCAL_ADDR_COPY;
    }

    if (body->type == IR_BIN && ((struct ir_bin *) body->ir)->op == TOK_PLUS) {
        struct ir_bin *bin = body->ir;

        if (array_sym(bin->lhs, from) && index_operand(bin->rhs)) {
            *index = bin->rhs;
            return LOCAL_ADDR_ARRAY;
        }

        if (array_sym(bin->rhs, from) && index_operand(bin->lhs)) {
            *index = bin->lhs;
            return LOCAL_ADDR_ARRAY;
        }
    }

    return LOCAL_ADDR_NONE;
}

static bool owner_set(uint64_t pointer, uint64_t array)
{
    uint64_t curr = 0;

    if (!local_array_owner(pointer, &curr)) {
        hashmap_put(&pointers, pointer, array);
        return 1;
    }

    if (curr == array || curr == OWNER_BAD)
        return 0;

    escape(curr);
    escape(array);
    hashmap_put(&pointers, pointer, OWNER_BAD);
    return 1;
}

static void escape_all()
{
    hashmap_foreach(&arrays, k, v) {
        (void) v;
        escape(k);
    }
}

/* Occurrence of a symbol outside of the accepted address forms. */
static void visit_sym(struct ir_sym *sym, bool store_dst)
{
    uint64_t array = 0;

    if (hashmap_has(&arrays, sym->idx)) {
        escape(sym->idx);
        return;
    }

    if (!local_array_owner(sym->idx, &array))
        return;

    if (!sym->deref || sym->addr_of)
        escape(array);
    else if (!store_dst && array != OWNER_BAD)
        hashmap_put(&arrays_read, array, 1);
}

static void visit_expr(struct ir_node *ir)
{
    if (!ir)
        return;

    switch (ir->type) {
    case IR_IMM:
    case IR_STRING:
        break;
    case IR_SYM:
        visit_sym(ir->ir, 0);
        break;
    case IR_BIN:
        visit_expr(((struct ir_bin *) ir->ir)->lhs);
        visit_expr(((struct ir_bin *) ir->ir)->rhs);
        break;
    case IR_FN_CALL:
        for (struct ir_node *arg = ((struct ir_fn_call *) ir->ir)->args; arg; arg = arg->next)
            visit_expr(arg);
        break;
    default:
        /* Unknown expression, nothing can be assumed. */
        escape_all();
        break;
    }
}

static void visit_stmt(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_STORE: {
        struct ir_store *store = ir->ir;
        struct ir_sym   *dst   = store->idx->ir;
        uint64_t         from  = 0;
        struct ir_node  *index = NULL;

        switch (local_array_address(store, &from, &index)) {
        case LOCAL_ADDR_ARRAY:
            visit_expr(index);
            return;
        case LOCAL_ADDR_COPY:
            return;
        default:
            break;
        }

        /* Pointer into an array computed some other way. */
        if (!dst->deref && local_array_owner(dst->idx, &from))
            escape(from);

        visit_sym(dst, 1);
        visit_expr(store->body);
        break;
    }
    case IR_COND:
        visit_expr(((struct ir_cond *) ir->ir)->cond);
        break;
    case IR_RET:
        visit_expr(((struct ir_ret *) ir->ir)->body);
        break;
    case IR_FN_CALL:
        visit_expr(ir);
        break;
    case IR_ALLOCA:
    case IR_ALLOCA_ARRAY:
    case IR_JUMP:
    case IR_PHI:
        break;
    default:
        escape_all();
        break;
    }
}

void local_arrays_collect(struct ir_fn_decl *decl)
{
    bool changed = 1;

    hashmap_reset(&arrays,       64);
    hashmap_reset(&pointers,     64);
    hashmap_reset(&arrays_read,  64);
    hashmap_reset(&pointer_vars, 64);
    hashmap_reset(&escaped,      64);

    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_ALLOCA_ARRAY) {
            struct ir_alloca_array *alloca = it->ir;

            if (alloca->dt == D_T_INT &&
                alloca->arity_size == 1 &&
                alloca->arity[0] > 0)
                hashmap_put(&arrays, alloca->idx, alloca->arity[0]);
        }

        if (it->type == IR_ALLOCA) {
            struct ir_alloca *alloca = it->ir;

            if (alloca->dt == D_T_INT && alloca->ptr_depth == 1)
                hashmap_put(&pointer_vars, alloca->idx, 1);
        }
    }

    /* Which array each pointer points into. Copies may come before
       the pointers they copy. */
    while (changed) {
        changed = 0;

        for (struct ir_node *it = decl->body; it; it = it->next) {
            uint64_t        from  = 0;
            uint64_t        array = 0;
            struct ir_node *index = NULL;

            if (it->type != IR_STORE)
                continue;

            struct ir_store *store = it->ir;
            uint64_t         dst   = ((struct ir_sym *) store->idx->ir)->idx;

            switch (local_array_address(store, &from, &index)) {
            case LOCAL_ADDR_ARRAY:
                changed |= owner_set(dst, from);
                break;
            case LOCAL_ADDR_COPY:
                if (local_array_owner(from, &array))
                    changed |= owner_set(dst, array);
                break;
            default:
                break;
            }
        }
    }

    /* Everything else must be a dereference. */
    for (struct ir_node *it = decl->body; it; it = it->next)
        visit_stmt(it);

    hashmap_foreach(&escaped, array, v) {
        (void) v;
        hashmap_remove(&arrays, array);
    }

    hashmap_foreach(&pointers, pointer, array) {
        if (!hashmap_has(&arrays, array))
            hashmap_remove(&pointers, pointer);
    }

    hashmap_destroy(&escaped);
}

void local_arrays_cleanup()
{
    hashmap_destroy(&arrays);
    hashmap_destroy(&pointers);
    hashmap_destroy(&arrays_read);
    hashmap_destroy(&pointer_vars);
}

bool local_array_size(uint64_t array, uint64_t *size)
{
    bool     ok  = 0;
    uint64_t got = hashmap_get(&arrays, array, &ok);

    if (ok)
        *size = got;

    return ok;
}

bool local_array_element(struct ir_store *store, uint64_t *array, uint64_t *index)
{
    struct ir_node *at   = NULL;
    uint64_t        size = 0;

    if (local_array_address(store, array, &at) != LOCAL_ADDR_ARRAY ||
       !local_array_size(*array, &size))
        return 0;

    if (!at) {
        *index = 0;
        return 1;
    }

    if (at->type != IR_IMM || ((struct ir_imm *) at->ir)->type != IMM_INT)
        return 0;

    int32_t i = ((struct ir_imm *) at->ir)->imm.__int;

    if (i < 0 || (uint64_t) i >= size)
        return 0;

    *index = (uint64_t) i;
    return 1;
}

bool local_array_is_read(uint64_t array)
{
    return hashmap_has(&arrays_read, array);
}
