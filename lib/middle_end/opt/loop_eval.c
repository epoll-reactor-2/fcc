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
     - consist of stores to scalar `int` and `float` variables (see
       scev.h), jumps and conditions over them, without mixing the
       two types in one operation.

   Values the variables have when the loop is entered are found by
   their versions: the one a phi node of the header takes from
   outside of the loop, or the one read, if the loop does not write
   the variable. This version must be defined by a store of an
   immediate. A variable which has no known value may still be
   written by the loop before it is read.

   Execution follows the target: `int` wraps around modulo 2^32,
   `float` is IEEE 754 single precision. It gives up, and the loop
   is left as is, when

     - a variable without a known value is read;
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
#include "middle_end/opt/loop_emit.h"
#include "middle_end/opt/scev.h"
#include "util/hashmap.h"
#include "util/vector.h"
#include <math.h>
#include <string.h>

/**********************************************
 **           Floating point                 **
 **********************************************/
bool loop_eval_float_arith(int op, float l, float r, float *out)
{
    /* Stored, hence rounded to single precision, whatever precision
       the host computes expressions with. */
    volatile float v = 0.0f;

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

bool loop_eval_float_cmp(int op, float l, float r, int32_t *out)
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
    float   f;
};

/* Storage of one value: a variable, an immediate, or the value of
   an expression nested in another one. */
struct eval_slot {
    uint64_t          sym;
    bool              is_float;
    /* Has a value. */
    bool              defined;
    union eval_value  value;
    /* Some statement of the loop stores to the variable. */
    bool              written;
    /* Such statement was executed. */
    bool              dirty;
    /* Version read by the loop, if it does not write the variable. */
    bool              read;
    /* Version the variable has when the loop is entered. */
    uint64_t          entry;
    /* Occurrence of the variable, which has its type information. */
    struct ir_sym    *proto;
};

enum eval_kind {
    /* dst = l op r */
    EVAL_INT,
    EVAL_FLOAT,
    EVAL_FLOAT_CMP,
    /* dst = l */
    EVAL_COPY,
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
        *slot = eval_slot_new(e, sym->idx, dt == D_T_FLOAT);
        vector_at(e->slots, *slot).proto = sym;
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
        if (!eval_sym(e, ir, out)) {
            return 0;
        }

        struct eval_slot *slot = &vector_at(e->slots, *out);

        if (!slot->read) {
            slot->read  = 1;
            slot->entry = ((struct ir_sym *) ir->ir)->ssa_idx;
        }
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

static bool eval_store(struct eval *e, struct ir_store *store)
{
    uint32_t dst = 0;
    uint32_t src = 0;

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

            hashmap_put(inner, version_key(dst->idx, dst->ssa_idx), 1);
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

/* The version is known, if it is defined by a store of an immediate
   of the type of the variable. */
static void eval_entry_values(struct eval *e)
{
    eval_entry_versions(e);

    for (struct ir_node *it = e->decl->body; it; it = it->next) {
        bool ok = 0;

        if (it->type != IR_STORE || hashmap_has(&e->start, (uint64_t) it)) {
            continue;
        }

        struct ir_store *store = it->ir;
        struct ir_sym   *dst   = store->idx->ir;

        if (dst->deref || dst->addr_of || store->body->type != IR_IMM) {
            continue;
        }

        uint64_t k = hashmap_get(&e->slot_of, dst->idx, &ok);

        if (!ok) {
            continue;
        }

        struct eval_slot *slot = &vector_at(e->slots, k);
        struct ir_imm    *imm  = store->body->ir;

        if (slot->entry == IR_NO_SSA_IDX || slot->entry != dst->ssa_idx) {
            continue;
        }

        if (slot->is_float && imm->type == IMM_FLOAT) {
            slot->value.f = imm->imm.__float;
            slot->defined = 1;
        }

        if (!slot->is_float && imm->type == IMM_INT) {
            slot->value.i = imm->imm.__int;
            slot->defined = 1;
        }
    }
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
    struct eval_slot *slots = e->slots.data;
    struct eval_op   *ops   = e->ops.data;
    uint32_t          end   = (uint32_t) e->ops.count;
    uint32_t          pc    = 0;
    uint64_t          hash  = eval_fingerprint(e);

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
        case EVAL_INT:
            if (!l->defined || !r->defined ||
                !scev_compute_int(op->op, l->value.i, r->value.i, &dst->value.i)) {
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

        dst->defined = 1;
        dst->dirty   = 1;
        ++pc;
    }

    return 1;
}

/**********************************************
 **             Replacement                  **
 **********************************************/
static struct ir_node *eval_result(struct eval_slot *slot)
{
    enum data_type  dt   = slot->is_float ? D_T_FLOAT : D_T_INT;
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

    /* Variables nobody reads after the loop are dropped with it. */
    vector_foreach(e->slots, k) {
        struct eval_slot *slot = &vector_at(e->slots, k);

        if (slot->sym == NO_SYM || !slot->dirty || !scev_used_outside(e->decl, &loop, slot->sym)) {
            continue;
        }

        struct ir_node *store = eval_result(slot);

        memcpy(&store->meta, &e->latch->meta, sizeof (store->meta));
        store->meta.block_depth = depth;

        loop_insert_before(e->decl, e->after, store);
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

    hashmap_init(&e.start,   64);
    hashmap_init(&e.slot_of, 64);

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
    vector_free(e.slots);
    vector_free(e.ops);

    return ok;
}
