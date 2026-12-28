/* loop_eval.c - Loops computed at compile time.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* A loop whose every input is a constant computes constants, so it
   is replaced with stores of the values its variables have when it
   ends:

       float s    = 0.0;
       float sign = 1.0;

       for (float n = 0.0; n < 1000000.0; n += 1.0) {
           s    = s + sign / (2.0 * n + 1.0);
           sign = sign * -1.0;
       }

   becomes

       s = 0.785399

   and the same for `sign` and `n`, if they are read after the loop.

   This is what the closed form of a series is, when everything it
   depends on is known. It is found by running the loop here, since
   nothing else gives the same bits: each partial sum of floating
   point numbers is rounded and integers wrap around, so the result
   is not the value of the formula the series has in mathematics.

   The loop is the part of the function from the target of a back
   edge (the header) to the back edge itself, whatever is inside:
   branches, `break`, nested loops, a condition in front of the body
   (`for`, `while`) or after it (`do`). It must

     - be entered only through the header and left only to the
       statement right after it;
     - consist of stores to scalar `int`, `float` and `double` variables (see
       scev.h), jumps and conditions over them, without mixing the
       two types in one operation. Elements of local arrays (see
       local_array.h) are variables too: `p = a + i`, `*p = x` and
       `x = *p` are computed as well.

   Values the variables have when the loop is entered are found by
   their versions: the one a phi node of the header takes from
   outside of the loop, or the one read, if the loop does not write
   the variable. This version must be defined by a store of an
   immediate. A variable which has no known value may still be
   written by the loop before it is read.

   Elements of arrays have no versions. The value of an element is
   known, if the last store to it, in the code which always runs
   right before the loop, is a store of an immediate:

       mem[0] = 3;
       mem[1] = 5;
       for (int i = 0; i < 2; ++i)     sum = 8
           sum += mem[i];

   Elements written by the loop are stored after it with the values
   they have at the end.

   Execution follows the target: `int` wraps around modulo 2^32,
   floating point operations are IEEE 754 binary64 and a `float`
   variable keeps its value rounded to binary32. It gives up, and the loop
   is left as is, when

     - a variable or an element without a known value is read;
     - an element out of the array is addressed;
     - an operation traps (division by zero) or depends on the
       target (shift by more than 31, infinity, NaN);
     - LOOP_EVAL_MAX_STEPS operations are done and the loop still
       runs. Such loop is remembered, since passes are repeated and
       it is not worth of running it again and again.

   \pre Computed CFG, dominator tree and SSA form. */

#include "middle_end/opt/loop_eval.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/dom.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/type.h"
#include "middle_end/opt/local_array.h"
#include "middle_end/opt/loop_emit.h"
#include "middle_end/opt/scev.h"
#include "util/alloc.h"
#include "util/hashmap.h"
#include "util/vector.h"
#include <math.h>
#include <string.h>

/**********************************************
 **           Floating point                 **
 **********************************************/
bool loop_eval_float_arith(int op, double l, double r, double *out)
{
    /* Stored, hence rounded to binary64, whatever precision the host
       computes expressions with. */
    volatile double v = 0.0;

    if (!isfinite(l) || !isfinite(r)) {
        return 0;
    }

    switch (op) {
    case TOK_PLUS:  v = l + r; break;
    case TOK_MINUS: v = l - r; break;
    case TOK_STAR:  v = l * r; break;
    case TOK_SLASH: v = l / r; break;
    default:        return 0;
    }

    if (!isfinite(v)) {
        return 0;
    }

    *out = v;
    return 1;
}

bool loop_eval_float_cmp(int op, double l, double r, int32_t *out)
{
    if (!isfinite(l) || !isfinite(r)) {
        return 0;
    }

    switch (op) {
    case TOK_EQ:  *out = l == r; return 1;
    case TOK_NEQ: *out = l != r; return 1;
    case TOK_GT:  *out = l  > r; return 1;
    case TOK_LT:  *out = l  < r; return 1;
    case TOK_GE:  *out = l >= r; return 1;
    case TOK_LE:  *out = l <= r; return 1;
    default:      return 0;
    }
}

/**********************************************
 **               Program                    **
 **********************************************/
/* Slot of an immediate or of a temporary. */
#define NO_SYM UINT64_MAX

union eval_value {
    int32_t i;
    double  f;
};

/* Storage of one value: a variable, an immediate, or the value of
   an expression nested in another one. */
struct eval_slot {
    uint64_t          sym;
    bool              is_float;
    /* Variable of type `float`: its value is rounded to it. */
    bool              is_single;
    /* Has a value. */
    bool              defined;
    union eval_value  value;
    /* Some statement of the loop stores to the variable. */
    bool              written;
    /* Such statement was executed. */
    bool              dirty;
    /* Version read by the loop, if it does not write the variable. */
    bool              read;
    /* Read outside of the loop. */
    bool              used;
    /* Version the variable has when the loop is entered. */
    uint64_t          entry;
    /* Occurrence of the variable, which has its type information. */
    struct ir_sym    *proto;
    /* Pointer into a local array. Its value is the index of the
       element it points to, always inside of the array. */
    bool              is_ptr;
    /* The array, see struct eval. */
    uint32_t          array;
};

/* Element of a local array. */
struct eval_cell {
    int32_t value;
    bool    defined;
    /* Some store to the element was executed. */
    bool    dirty;
};

struct eval_array {
    uint64_t       sym;
    /* Its elements are cells [base, base + size). */
    uint32_t       base;
    uint32_t       size;
    /* Occurrence of the array, which has its type information. */
    struct ir_sym *proto;
};

enum eval_kind {
    /* dst = l op r */
    EVAL_INT,
    EVAL_FLOAT,
    EVAL_FLOAT_CMP,
    /* dst = l */
    EVAL_COPY,
    /* dst = array + l */
    EVAL_ADDR,
    /* dst = *l */
    EVAL_LOAD,
    /* *dst = l */
    EVAL_STORE,
    /* if l != 0 goto target */
    EVAL_BRANCH,
    EVAL_JUMP
};

struct eval_op {
    enum eval_kind  kind;
    int             op;
    uint32_t        dst;
    uint32_t        l;
    uint32_t        r;
    /* Statement to go to, and the operation it starts with. The loop
       is left by going to the operation after the last one. */
    struct ir_node *to;
    uint32_t        target;
};

struct eval {
    struct ir_fn_decl          *decl;
    struct ir_node             *header;
    struct ir_node             *latch;
    /* Where control goes when the loop is left. */
    struct ir_node             *after;
    /* Key:   statement of the loop.
       Value: index of the first operation at or after it. */
    hashmap_t                   start;
    /* Key:   symbol index.
       Value: its slot. */
    hashmap_t                   slot_of;
    vector_t(struct eval_slot)  slots;
    vector_t(struct eval_op)    ops;
    /* Key:   symbol index of a local array the loop accesses.
       Value: its index in `arrays`. */
    hashmap_t                   array_of;
    vector_t(struct eval_array) arrays;
    vector_t(struct eval_cell)  cells;
};

static uint32_t eval_slot_new(struct eval *e, uint64_t sym, bool is_float)
{
    struct eval_slot slot = {
        .sym      = sym,
        .is_float = is_float,
        .entry    = IR_NO_SSA_IDX
    };

    vector_push_back(e->slots, slot);
    return (uint32_t) (e->slots.count - 1);
}

/* Slot of a scalar variable. */
static bool eval_sym(struct eval *e, struct ir_node *ir, uint32_t *slot)
{
    enum data_type dt = D_T_UNKNOWN;
    bool           ok = 0;

    if (ir->type != IR_SYM) {
        return 0;
    }

    struct ir_sym *sym = ir->ir;

    if (sym->deref || sym->addr_of || !scev_scalar_type(sym->idx, &dt)) {
        return 0;
    }

    *slot = (uint32_t) hashmap_get(&e->slot_of, sym->idx, &ok);

    if (!ok) {
        *slot = eval_slot_new(e, sym->idx, data_type_is_float(dt));
        vector_at(e->slots, *slot).proto = sym;
        vector_at(e->slots, *slot).is_single = dt == D_T_FLOAT;
        hashmap_put(&e->slot_of, sym->idx, *slot);
    }

    return 1;
}

static uint32_t eval_int_const(struct eval *e, int32_t value)
{
    uint32_t slot = eval_slot_new(e, NO_SYM, 0);

    vector_at(e->slots, slot).value.i = value;
    vector_at(e->slots, slot).defined = 1;

    return slot;
}

/* The variable is read here. If the loop does not write it, this is
   the version it enters the loop with. */
static void eval_read(struct eval *e, uint32_t slot, struct ir_sym *sym)
{
    struct eval_slot *s = &vector_at(e->slots, slot);

    if (!s->read) {
        s->read  = 1;
        s->entry = sym->ssa_idx;
    }
}

/* Some occurrence of a local array. There is one wherever a pointer
   into it is computed. */
static struct ir_sym *eval_array_proto(struct eval *e, uint64_t array)
{
    for (struct ir_node *it = e->decl->body; it; it = it->next) {
        struct ir_node *index = NULL;
        uint64_t        from  = 0;

        if (it->type != IR_STORE) {
            continue;
        }

        struct ir_store *store = it->ir;

        if (local_array_address(store, &from, &index) != LOCAL_ADDR_ARRAY || from != array) {
            continue;
        }

        if (store->body->type == IR_SYM) {
            return store->body->ir;
        }

        struct ir_bin *bin = store->body->ir;

        return bin->lhs == index ? bin->rhs->ir : bin->lhs->ir;
    }

    return NULL;
}

/* Cells of a local array. */
static bool eval_array(struct eval *e, uint64_t sym, uint32_t *out)
{
    struct eval_array array = { .sym = sym, .base = (uint32_t) e->cells.count };
    struct eval_cell  cell  = {0};
    uint64_t          size  = 0;
    bool              ok    = 0;

    *out = (uint32_t) hashmap_get(&e->array_of, sym, &ok);

    if (ok) {
        return 1;
    }

    if (!local_array_size(sym, &size) || e->cells.count + size > LOOP_EVAL_MAX_ELEMS) {
        return 0;
    }

    array.size  = (uint32_t) size;
    array.proto = eval_array_proto(e, sym);

    if (!array.proto) {
        return 0;
    }

    for (uint64_t k = 0; k < size; ++k) {
        vector_push_back(e->cells, cell);
    }

    *out = (uint32_t) e->arrays.count;
    vector_push_back(e->arrays, array);
    hashmap_put(&e->array_of, sym, *out);

    return 1;
}

/* Slot of a pointer into a local array. */
static bool eval_ptr(struct eval *e, struct ir_sym *sym, uint32_t *slot)
{
    uint64_t owner = 0;
    uint32_t array = 0;
    bool     ok    = 0;

    if (sym->addr_of || !local_array_owner(sym->idx, &owner)) {
        return 0;
    }

    *slot = (uint32_t) hashmap_get(&e->slot_of, sym->idx, &ok);

    if (!ok) {
        if (!eval_array(e, owner, &array)) {
            return 0;
        }

        *slot = eval_slot_new(e, sym->idx, 0);
        vector_at(e->slots, *slot).proto  = sym;
        vector_at(e->slots, *slot).is_ptr = 1;
        vector_at(e->slots, *slot).array  = array;
        hashmap_put(&e->slot_of, sym->idx, *slot);
    }

    return 1;
}

static bool float_arith(int op)
{
    return op == TOK_PLUS || op == TOK_MINUS || op == TOK_STAR || op == TOK_SLASH;
}

static bool float_cmp(int op)
{
    return op == TOK_EQ || op == TOK_NEQ ||
           op == TOK_GT || op == TOK_LT  ||
           op == TOK_GE || op == TOK_LE;
}

/* Operations which leave the value of `ir` in the slot `*out`. The
   value of a binary operation is put to `*dst`, if given. */
static bool eval_expr(struct eval *e, struct ir_node *ir, const uint32_t *dst, uint32_t *out)
{
    switch (ir->type) {
    case IR_IMM: {
        struct ir_imm *imm = ir->ir;

        if (imm->type != IMM_INT && imm->type != IMM_FLOAT) {
            return 0;
        }

        *out = eval_slot_new(e, NO_SYM, imm->type == IMM_FLOAT);

        struct eval_slot *slot = &vector_at(e->slots, *out);

        if (slot->is_float) {
            slot->value.f = imm->imm.__float;
        } else {
            slot->value.i = imm->imm.__int;
        }
        slot->defined = 1;
        return 1;
    }
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;

        /* *p */
        if (sym->deref) {
            struct eval_op op = { .kind = EVAL_LOAD };

            if (!eval_ptr(e, sym, &op.l)) {
                return 0;
            }

            eval_read(e, op.l, sym);
            op.dst = eval_slot_new(e, NO_SYM, 0);

            vector_push_back(e->ops, op);
            *out = op.dst;
            return 1;
        }

        if (!eval_sym(e, ir, out)) {
            return 0;
        }

        eval_read(e, *out, sym);
        return 1;
    }
    case IR_BIN: {
        struct ir_bin  *bin = ir->ir;
        struct eval_op  op  = { .op = bin->op };
        bool            res = 0;

        if (!eval_expr(e, bin->lhs, NULL, &op.l) ||
            !eval_expr(e, bin->rhs, NULL, &op.r)) {
            return 0;
        }

        if (vector_at(e->slots, op.l).is_float != vector_at(e->slots, op.r).is_float) {
            return 0;
        }

        if (!vector_at(e->slots, op.l).is_float) {
            op.kind = EVAL_INT;
        } else if (float_arith(bin->op)) {
            op.kind = EVAL_FLOAT;
            res     = 1;
        } else if (float_cmp(bin->op)) {
            op.kind = EVAL_FLOAT_CMP;
        } else {
            return 0;
        }

        if (!dst) {
            op.dst = eval_slot_new(e, NO_SYM, res);
        } else if (vector_at(e->slots, *dst).is_float == res) {
            op.dst = *dst;
        } else {
            return 0;
        }

        vector_push_back(e->ops, op);
        *out = op.dst;
        return 1;
    }
    default:
        return 0;
    }
}

/* *p = x */
static bool eval_elem_store(struct eval *e, struct ir_store *store)
{
    struct ir_sym  *sym = store->idx->ir;
    struct eval_op  op  = { .kind = EVAL_STORE };

    /* The pointer is read, not written. */
    if (!eval_ptr(e, sym, &op.dst)) {
        return 0;
    }

    eval_read(e, op.dst, sym);

    if (!eval_expr(e, store->body, NULL, &op.l) || vector_at(e->slots, op.l).is_float) {
        return 0;
    }

    vector_push_back(e->ops, op);
    return 1;
}

/* p = a + i, p = a, p = q */
static bool eval_address(struct eval *e, struct ir_store *store, uint32_t dst)
{
    struct eval_op  op    = { .kind = EVAL_ADDR, .dst = dst };
    struct ir_node *index = NULL;
    uint64_t        from  = 0;

    vector_at(e->slots, dst).written = 1;

    switch (local_array_address(store, &from, &index)) {
    case LOCAL_ADDR_ARRAY:
        if (!index) {
            op.l = eval_int_const(e, 0);
        } else if (!eval_expr(e, index, NULL, &op.l) || vector_at(e->slots, op.l).is_float) {
            return 0;
        }
        break;
    case LOCAL_ADDR_COPY: {
        struct ir_sym *src = store->body->ir;

        op.kind = EVAL_COPY;

        if (!eval_ptr(e, src, &op.l)) {
            return 0;
        }

        eval_read(e, op.l, src);
        break;
    }
    default:
        return 0;
    }

    vector_push_back(e->ops, op);
    return 1;
}

static bool eval_store(struct eval *e, struct ir_store *store)
{
    uint32_t dst = 0;
    uint32_t src = 0;

    if (store->idx->type == IR_SYM) {
        struct ir_sym *sym = store->idx->ir;

        if (sym->deref) {
            return eval_elem_store(e, store);
        }

        if (eval_ptr(e, sym, &dst)) {
            return eval_address(e, store, dst);
        }
    }

    if (!eval_sym(e, store->idx, &dst)) {
        return 0;
    }

    vector_at(e->slots, dst).written = 1;

    if (!eval_expr(e, store->body, &dst, &src)) {
        return 0;
    }

    if (src != dst) {
        struct eval_op op = { .kind = EVAL_COPY, .dst = dst, .l = src };

        if (vector_at(e->slots, dst).is_float != vector_at(e->slots, src).is_float) {
            return 0;
        }

        vector_push_back(e->ops, op);
    }

    return 1;
}

static bool eval_cond(struct eval *e, struct ir_cond *cond)
{
    struct eval_op op = { .kind = EVAL_BRANCH, .to = cond->target };

    if (!eval_expr(e, cond->cond, NULL, &op.l) || vector_at(e->slots, op.l).is_float) {
        return 0;
    }

    vector_push_back(e->ops, op);
    return 1;
}

/* Operations of the statements from the header to the back edge. */
static bool eval_compile(struct eval *e)
{
    for (struct ir_node *it = e->header; ; it = it->next) {
        /* The back edge is not below its target. */
        if (!it) {
            return 0;
        }

        hashmap_put(&e->start, (uint64_t) it, e->ops.count);

        switch (it->type) {
        /* Declarations do nothing, phi nodes mean nothing. */
        case IR_ALLOCA:
        case IR_PHI:
            break;
        case IR_STORE:
            if (!eval_store(e, it->ir)) {
                return 0;
            }
            break;
        case IR_COND:
            if (!eval_cond(e, it->ir)) {
                return 0;
            }
            break;
        case IR_JUMP: {
            struct eval_op op = {
                .kind = EVAL_JUMP,
                .to   = ((struct ir_jump *) it->ir)->target
            };

            vector_push_back(e->ops, op);
            break;
        }
        default:
            return 0;
        }

        if (it == e->latch) {
            break;
        }
    }

    vector_foreach(e->ops, k) {
        struct eval_op *op = &vector_at(e->ops, k);
        bool            ok = 0;

        if (op->kind != EVAL_BRANCH && op->kind != EVAL_JUMP) {
            continue;
        }

        if (op->to == e->after) {
            op->target = (uint32_t) e->ops.count;
            continue;
        }

        op->target = (uint32_t) hashmap_get(&e->start, (uint64_t) op->to, &ok);

        /* Leaves the loop to somewhere else. */
        if (!ok) {
            return 0;
        }
    }

    return 1;
}

/* Control comes from outside only to the header, and only to enter
   the loop. Another back edge below (`continue` makes the first of
   two) means the statements are only a part of the loop: the rest of
   it would run them again with the values they have left. */
static bool eval_entries(struct eval *e)
{
    for (struct ir_node *it = e->decl->body; it; it = it->next) {
        struct ir_node *target = NULL;

        if (it->type == IR_JUMP) {
            target = ((struct ir_jump *) it->ir)->target;
        } else if (it->type == IR_COND) {
            target = ((struct ir_cond *) it->ir)->target;
        } else {
            continue;
        }

        if (hashmap_has(&e->start, (uint64_t) it) ||
           !hashmap_has(&e->start, (uint64_t) target)) {
            continue;
        }

        if (target != e->header || ir_dominates(e->header, it)) {
            return 0;
        }
    }

    return 1;
}

/**********************************************
 **           Values at the entry            **
 **********************************************/
static uint64_t version_key(uint64_t sym, uint64_t ssa_idx)
{
    return (sym << 32) | (ssa_idx & UINT32_MAX);
}

/* Versions defined by the loop, phi nodes of the header included. */
static void eval_versions(struct eval *e, hashmap_t *inner)
{
    for (struct ir_node *it = e->header->prev; it && it->type == IR_PHI; it = it->prev) {
        struct ir_phi *phi = it->ir;

        hashmap_put(inner, version_key(phi->sym_idx, phi->ssa_idx), 1);
    }

    for (struct ir_node *it = e->header; ; it = it->next) {
        if (it->type == IR_PHI) {
            struct ir_phi *phi = it->ir;

            hashmap_put(inner, version_key(phi->sym_idx, phi->ssa_idx), 1);
        }

        if (it->type == IR_STORE) {
            struct ir_sym *dst = ((struct ir_store *) it->ir)->idx->ir;

            /* `*p = x` reads `p`. */
            if (!dst->deref) {
                hashmap_put(inner, version_key(dst->idx, dst->ssa_idx), 1);
            }
        }

        if (it == e->latch) {
            break;
        }
    }
}

/* A variable written by the loop enters it with the version, which
   the phi node of the header takes from outside. */
static void eval_entry_versions(struct eval *e)
{
    hashmap_t inner = {0};

    hashmap_init(&inner, 64);
    eval_versions(e, &inner);

    vector_foreach(e->slots, k) {
        if (vector_at(e->slots, k).written) {
            vector_at(e->slots, k).entry = IR_NO_SSA_IDX;
        }
    }

    for (struct ir_node *it = e->header->prev; it && it->type == IR_PHI; it = it->prev) {
        struct ir_phi *phi   = it->ir;
        bool           ok    = 0;
        uint64_t       k     = hashmap_get(&e->slot_of, phi->sym_idx, &ok);
        uint64_t       entry = IR_NO_SSA_IDX;
        bool           found = 0;

        if (!ok || !vector_at(e->slots, k).written) {
            continue;
        }

        for (uint64_t j = 0; j < phi->args_count; ++j) {
            uint64_t v = phi->args[j].ssa_idx;

            if (v != IR_NO_SSA_IDX && hashmap_has(&inner, version_key(phi->sym_idx, v))) {
                continue;
            }

            /* Not defined on some way to the loop, or the ways bring
               different versions. */
            if (v == IR_NO_SSA_IDX || (found && entry != v)) {
                entry = IR_NO_SSA_IDX;
                break;
            }

            entry = v;
            found = 1;
        }

        vector_at(e->slots, k).entry = entry;
    }

    hashmap_destroy(&inner);
}

/* Element each pointer version points to, if it is a constant one:

       p = a + 2
       q = p

   A version has one definition, so this holds wherever it is used.

   Key:   (pointer, version), see version_key().
   Value: index of the element. */
static void eval_addresses(struct eval *e, hashmap_t *addrs)
{
    for (struct ir_node *it = e->decl->body; it; it = it->next) {
        struct ir_node *at    = NULL;
        uint64_t        from  = 0;
        uint64_t        index = 0;
        bool            ok    = 0;

        if (it->type != IR_STORE) {
            continue;
        }

        struct ir_store *store = it->ir;
        struct ir_sym   *dst   = store->idx->ir;

        if (dst->deref || dst->addr_of ||
            dst->ssa_idx == IR_NO_SSA_IDX ||
           !local_array_owner(dst->idx, &from)) {
            continue;
        }

        if (local_array_element(store, &from, &index)) {
            ok = 1;
        } else if (local_array_address(store, &from, &at) == LOCAL_ADDR_COPY) {
            struct ir_sym *src = store->body->ir;

            if (src->ssa_idx != IR_NO_SSA_IDX) {
                index = hashmap_get(addrs, version_key(src->idx, src->ssa_idx), &ok);
            }
        }

        if (ok) {
            hashmap_put(addrs, version_key(dst->idx, dst->ssa_idx), index);
        }
    }
}

/* *p = x in front of the loop, the walk goes from the loop up. The
   first store met for an element is the last one executed. */
static void eval_entry_store(struct eval *e, struct ir_store *store, hashmap_t *addrs, bool *decided)
{
    struct ir_sym *dst   = store->idx->ir;
    uint64_t       owner = 0;
    uint64_t       k     = 0;
    uint64_t       index = 0;
    bool           ok    = 0;

    /* Other stores do not reach local arrays. */
    if (!dst->deref || !local_array_owner(dst->idx, &owner)) {
        return;
    }

    k = hashmap_get(&e->array_of, owner, &ok);

    /* Not accessed by the loop. */
    if (!ok) {
        return;
    }

    struct eval_array *array = &vector_at(e->arrays, k);

    ok = 0;

    if (dst->ssa_idx != IR_NO_SSA_IDX) {
        index = hashmap_get(addrs, version_key(dst->idx, dst->ssa_idx), &ok);
    }

    /* Any element might be written. */
    if (!ok) {
        for (uint32_t j = 0; j < array->size; ++j) {
            decided[array->base + j] = 1;
        }
        return;
    }

    if (decided[array->base + index]) {
        return;
    }

    decided[array->base + index] = 1;

    if (store->body->type == IR_IMM && ((struct ir_imm *) store->body->ir)->type == IMM_INT) {
        struct eval_cell *cell = &vector_at(e->cells, array->base + index);

        cell->value   = ((struct ir_imm *) store->body->ir)->imm.__int;
        cell->defined = 1;
    }
}

/* Elements have no versions, so their values are taken from the
   stores which always run right before the loop: those between the
   loop and the nearest place above it, where control flow splits or
   joins. Elements not stored there are unknown. */
static void eval_entry_memory(struct eval *e, hashmap_t *addrs)
{
    hashmap_t  targets = {0};
    bool      *decided = NULL;
    bool       falls   = 1;

    if (e->arrays.count == 0) {
        return;
    }

    hashmap_init(&targets, 64);

    for (struct ir_node *it = e->decl->body; it; it = it->next) {
        struct ir_node *target = NULL;

        if (it->type == IR_JUMP) {
            target = ((struct ir_jump *) it->ir)->target;
        } else if (it->type == IR_COND) {
            target = ((struct ir_cond *) it->ir)->target;
        }

        if (!target) {
            continue;
        }

        hashmap_put(&targets, (uint64_t) target, 1);

        /* The loop is entered by a jump too, which brings its own
           values. */
        if (target == e->header && !hashmap_has(&e->start, (uint64_t) it)) {
            falls = 0;
        }
    }

    decided = weak_calloc(e->cells.count, sizeof (bool));

    for (struct ir_node *it = e->header->prev; it && falls; it = it->prev) {
        switch (it->type) {
        case IR_STORE:
            eval_entry_store(e, it->ir, addrs, decided);
            break;
        /* Do not write memory. A call does not reach a local array. */
        case IR_ALLOCA:
        case IR_ALLOCA_ARRAY:
        case IR_PHI:
        case IR_FN_CALL:
            break;
        default:
            falls = 0;
            break;
        }

        /* Control comes here from somewhere else too. */
        if (hashmap_has(&targets, (uint64_t) it)) {
            break;
        }
    }

    weak_free(decided);
    hashmap_destroy(&targets);
}

/* The version is known, if it is defined by a store of an immediate
   of the type of the variable, or of a constant address in case of
   a pointer. */
static void eval_entry_values(struct eval *e)
{
    hashmap_t addrs = {0};

    hashmap_init(&addrs, 64);

    eval_addresses(e, &addrs);
    eval_entry_versions(e);
    eval_entry_memory(e, &addrs);

    for (struct ir_node *it = e->decl->body; it; it = it->next) {
        bool ok = 0;

        if (it->type != IR_STORE || hashmap_has(&e->start, (uint64_t) it)) {
            continue;
        }

        struct ir_store *store = it->ir;
        struct ir_sym   *dst   = store->idx->ir;

        if (dst->deref || dst->addr_of) {
            continue;
        }

        uint64_t k = hashmap_get(&e->slot_of, dst->idx, &ok);

        if (!ok) {
            continue;
        }

        struct eval_slot *slot = &vector_at(e->slots, k);

        if (slot->entry == IR_NO_SSA_IDX || slot->entry != dst->ssa_idx) {
            continue;
        }

        if (slot->is_ptr) {
            uint64_t index = hashmap_get(&addrs, version_key(dst->idx, dst->ssa_idx), &ok);

            if (ok) {
                slot->value.i = (int32_t) index;
                slot->defined = 1;
            }
            continue;
        }

        if (store->body->type != IR_IMM) {
            continue;
        }

        struct ir_imm *imm = store->body->ir;

        if (slot->is_float && imm->type == IMM_FLOAT) {
            slot->value.f = slot->is_single ? (double) (float) imm->imm.__float : imm->imm.__float;
            slot->defined = 1;
        }

        if (!slot->is_float && imm->type == IMM_INT) {
            slot->value.i = imm->imm.__int;
            slot->defined = 1;
        }
    }

    hashmap_destroy(&addrs);
}

/**********************************************
 **           Loops given up                 **
 **********************************************/
/* Fingerprints of the last loops which did not end in time. Same
   operations over the same values do not end in time again. */
static uint64_t given_up[32];
static uint64_t given_up_count;

static uint64_t mix(uint64_t hash, uint64_t value)
{
    /* FNV-1a over 64-bit words. */
    return (hash ^ value) * 0x100000001B3ULL;
}

static uint64_t eval_fingerprint(struct eval *e)
{
    uint64_t hash = 0xCBF29CE484222325ULL;

    vector_foreach(e->ops, k) {
        struct eval_op *op = &vector_at(e->ops, k);

        hash = mix(hash, op->kind);
        hash = mix(hash, (uint64_t) op->op);
        hash = mix(hash, op->dst);
        hash = mix(hash, op->l);
        hash = mix(hash, op->r);
        hash = mix(hash, op->target);
    }

    vector_foreach(e->slots, k) {
        struct eval_slot *slot = &vector_at(e->slots, k);

        hash = mix(hash, slot->is_float);
        hash = mix(hash, slot->defined);
        hash = mix(hash, slot->defined ? (uint32_t) slot->value.i : 0);
    }

    vector_foreach(e->cells, k) {
        struct eval_cell *cell = &vector_at(e->cells, k);

        hash = mix(hash, cell->defined);
        hash = mix(hash, cell->defined ? (uint32_t) cell->value : 0);
    }

    return hash;
}

static bool eval_given_up(uint64_t hash)
{
    uint64_t count = given_up_count < 32 ? given_up_count : 32;

    for (uint64_t k = 0; k < count; ++k) {
        if (given_up[k] == hash) {
            return 1;
        }
    }

    return 0;
}

/**********************************************
 **              Execution                   **
 **********************************************/
static bool eval_run(struct eval *e)
{
    struct eval_slot  *slots  = e->slots.data;
    struct eval_op    *ops    = e->ops.data;
    struct eval_array *arrays = e->arrays.data;
    struct eval_cell  *cells  = e->cells.data;
    uint32_t           end    = (uint32_t) e->ops.count;
    uint32_t           pc     = 0;
    uint64_t           hash   = eval_fingerprint(e);

    if (eval_given_up(hash)) {
        return 0;
    }

    for (uint64_t steps = 0; pc != end; ++steps) {
        struct eval_op   *op  = &ops[pc];
        struct eval_slot *dst = &slots[op->dst];
        struct eval_slot *l   = &slots[op->l];
        struct eval_slot *r   = &slots[op->r];

        if (steps == LOOP_EVAL_MAX_STEPS) {
            given_up[given_up_count++ % 32] = hash;
            return 0;
        }

        switch (op->kind) {
        case EVAL_JUMP:
            pc = op->target;
            continue;
        case EVAL_BRANCH:
            if (!l->defined) {
                return 0;
            }
            pc = l->value.i != 0 ? op->target : pc + 1;
            continue;
        case EVAL_COPY:
            if (!l->defined) {
                return 0;
            }
            dst->value = l->value;
            break;
        case EVAL_ADDR:
            /* Out of bounds access is left to happen at run time. */
            if (!l->defined || l->value.i < 0 || (uint32_t) l->value.i >= arrays[dst->array].size) {
                return 0;
            }
            dst->value.i = l->value.i;
            break;
        case EVAL_LOAD: {
            if (!l->defined) {
                return 0;
            }

            struct eval_cell *cell = &cells[arrays[l->array].base + (uint32_t) l->value.i];

            if (!cell->defined) {
                return 0;
            }
            dst->value.i = cell->value;
            break;
        }
        case EVAL_STORE: {
            if (!dst->defined || !l->defined) {
                return 0;
            }

            struct eval_cell *cell = &cells[arrays[dst->array].base + (uint32_t) dst->value.i];

            cell->value   = l->value.i;
            cell->defined = 1;
            cell->dirty   = 1;
            /* The pointer is not changed. */
            ++pc;
            continue;
        }
        case EVAL_INT:
            if (!l->defined || !r->defined ||
                !ir_eval_bin_imm(op->op, l->value.i, r->value.i, &dst->value.i)) {
                return 0;
            }
            break;
        case EVAL_FLOAT:
            if (!l->defined || !r->defined ||
                !loop_eval_float_arith(op->op, l->value.f, r->value.f, &dst->value.f)) {
                return 0;
            }
            break;
        case EVAL_FLOAT_CMP:
            if (!l->defined || !r->defined ||
                !loop_eval_float_cmp(op->op, l->value.f, r->value.f, &dst->value.i)) {
                return 0;
            }
            break;
        }

        /* Stored to `float` variable, hence rounded. */
        if (dst->is_single) {
            volatile float f = (float) dst->value.f;
            dst->value.f = f;
        }
        dst->defined = 1;
        dst->dirty   = 1;
        ++pc;
    }

    return 1;
}

/**********************************************
 **             Replacement                  **
 **********************************************/
/* The type pass may already be done, so new occurrences are typed
   as the existing ones. */
static struct ir_node *eval_sym_node(struct ir_sym *proto, bool deref)
{
    struct ir_node *node = ir_sym_init(proto->idx);
    struct ir_sym  *sym  = node->ir;

    sym->deref = deref;
    memcpy(&sym->type_info, &proto->type_info, sizeof (struct type));

    return node;
}

/* p = a + index */
static struct ir_node *eval_address_of(struct eval *e, struct eval_slot *ptr, uint32_t index)
{
    struct ir_sym *array = vector_at(e->arrays, ptr->array).proto;

    return ir_store_init(
        eval_sym_node(ptr->proto, 0),
        ir_bin_init(TOK_PLUS, eval_sym_node(array, 0), loop_int_imm(index))
    );
}

static void eval_emit(struct eval *e, uint64_t depth, struct ir_node *store)
{
    memcpy(&store->meta, &e->latch->meta, sizeof (store->meta));
    store->meta.block_depth = depth;

    loop_insert_before(e->decl, e->after, store);
}

/* Elements written by the loop get their last values:

       p = a + k
       *p = value

   through some pointer of the array, which had a value in the loop:
   there is one, since a store was executed through it. The pointer
   gets its own last value back afterwards, if it is read later. */
static void eval_store_elems(struct eval *e, uint64_t depth)
{
    vector_foreach(e->arrays, a) {
        struct eval_array *array = &vector_at(e->arrays, a);
        struct eval_slot  *ptr   = NULL;

        vector_foreach(e->slots, k) {
            struct eval_slot *slot = &vector_at(e->slots, k);

            if (slot->is_ptr && slot->array == a && slot->defined) {
                ptr = slot;
                break;
            }
        }

        for (uint32_t k = 0; ptr && k < array->size; ++k) {
            struct eval_cell *cell = &vector_at(e->cells, array->base + k);

            if (!cell->dirty) {
                continue;
            }

            eval_emit(e, depth, eval_address_of(e, ptr, k));
            eval_emit(e, depth, ir_store_init(
                eval_sym_node(ptr->proto, 1),
                loop_int_imm((uint32_t) cell->value)
            ));

            ptr->dirty = 1;
        }
    }
}

static struct ir_node *eval_result(struct eval *e, struct eval_slot *slot)
{
    if (slot->is_ptr) {
        return eval_address_of(e, slot, (uint32_t) slot->value.i);
    }

    enum data_type  dt   = !slot->is_float ? D_T_INT : slot->is_single ? D_T_FLOAT : D_T_DOUBLE;
    struct ir_node *sym  = ir_sym_init(slot->sym);
    struct ir_node *imm  = slot->is_float
        ? ir_imm_float_init(slot->value.f)
        : ir_imm_int_init((uint32_t) slot->value.i);
    struct ir_imm  *data = imm->ir;

    /* The type pass may already be done. */
    memcpy(&((struct ir_sym *) sym->ir)->type_info, &slot->proto->type_info, sizeof (struct type));
    data->type_info.dt    = dt;
    data->type_info.bytes = ir_type_size(dt);

    return ir_store_init(sym, imm);
}

static void eval_replace(struct eval *e)
{
    /* The loop is gone, what is left of it belongs to the block the
       loop was in. */
    uint64_t         depth  = meta_block_depth_outer(e->latch->meta.block_depth);
    struct scev_loop loop   = { .header = e->header, .latch = e->latch };
    ir_vector_t      region = {0};

    for (struct ir_node *it = e->header; ; it = it->next) {
        vector_push_back(region, it);

        if (it == e->latch) {
            break;
        }
    }

    /* Before anything is emitted: stores of elements below read
       pointers too. */
    vector_foreach(e->slots, k) {
        struct eval_slot *slot = &vector_at(e->slots, k);

        slot->used = slot->sym != NO_SYM && scev_used_outside(e->decl, &loop, slot->sym);
    }

    eval_store_elems(e, depth);

    /* Variables nobody reads after the loop are dropped with it. */
    vector_foreach(e->slots, k) {
        struct eval_slot *slot = &vector_at(e->slots, k);

        if (slot->dirty && slot->used) {
            eval_emit(e, depth, eval_result(e, slot));
        }
    }

    /* Declarations stay, phi nodes are dropped by SSA rebuild. */
    vector_foreach(region, k) {
        struct ir_node *it = vector_at(region, k);

        if (it->type != IR_ALLOCA && it->type != IR_PHI) {
            ir_stmt_remove(e->decl, it);
        } else {
            it->meta.block_depth = depth;
        }
    }

    vector_free(region);
}

/**********************************************
 **                 Driver                   **
 **********************************************/
bool loop_eval(struct ir_fn_decl *decl, struct ir_node *back_edge)
{
    struct eval e  = { .decl = decl, .latch = back_edge };
    bool        ok = 0;

    if (back_edge->type == IR_JUMP) {
        e.header = ((struct ir_jump *) back_edge->ir)->target;
    } else if (back_edge->type == IR_COND) {
        e.header = ((struct ir_cond *) back_edge->ir)->target;
    } else {
        return 0;
    }

    if (!e.header || !ir_dominates(e.header, back_edge)) {
        return 0;
    }

    /* A condition falls through here, when it is not taken. */
    e.after = back_edge->next;

    while (e.after && e.after->type == IR_PHI) {
        e.after = e.after->next;
    }

    if (!e.after) {
        return 0;
    }

    hashmap_init(&e.start,    64);
    hashmap_init(&e.slot_of,  64);
    hashmap_init(&e.array_of, 64);

    ok = eval_compile(&e) && eval_entries(&e);

    if (ok) {
        eval_entry_values(&e);
        ok = eval_run(&e);
    }

    if (ok) {
        eval_replace(&e);
    }

    hashmap_destroy(&e.start);
    hashmap_destroy(&e.slot_of);
    hashmap_destroy(&e.array_of);
    vector_free(e.slots);
    vector_free(e.ops);
    vector_free(e.arrays);
    vector_free(e.cells);

    return ok;
}
