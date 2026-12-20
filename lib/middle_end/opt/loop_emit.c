/* loop_emit.c - Generation of integer code for loop transformations.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/opt/loop_emit.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/type.h"
#include "middle_end/opt/scev.h"
#include <string.h>

/* Largest symbol index of the function, new variables go after it. */
static uint64_t sym_max;

void loop_emit_begin(struct ir_fn_decl *decl)
{
    sym_max = 0;

    for (struct ir_node *it = decl->args; it; it = it->next) {
        if (it->type == IR_ALLOCA && ((struct ir_alloca *) it->ir)->idx > sym_max) {
            sym_max = ((struct ir_alloca *) it->ir)->idx;
        }
    }

    for (struct ir_node *it = decl->body; it; it = it->next) {
        uint64_t idx = 0;

        if (it->type == IR_ALLOCA) {
            idx = ((struct ir_alloca *) it->ir)->idx;
        } else if (it->type == IR_ALLOCA_ARRAY) {
            idx = ((struct ir_alloca_array *) it->ir)->idx;
        } else {
            continue;
        }

        if (idx > sym_max) {
            sym_max = idx;
        }
    }
}

uint64_t loop_emit_fresh(void)
{
    return ++sym_max;
}

uint64_t loop_emit_mark(void)
{
    return sym_max;
}

void loop_emit_rewind(uint64_t mark)
{
    sym_max = mark;
}

void loop_insert_before(struct ir_fn_decl *decl, struct ir_node *pos, struct ir_node *ir)
{
    struct ir_node *prev = pos->prev;

    ir->prev = prev;
    ir->next = pos;
    pos->prev = ir;

    if (prev) {
        prev->next = ir;
    } else {
        decl->body = ir;
    }
}

struct ir_node *loop_int_sym(uint64_t idx)
{
    struct ir_node *node = ir_sym_init(idx);
    struct ir_sym  *sym  = node->ir;

    sym->type_info.dt    = D_T_INT;
    sym->type_info.bytes = ir_type_size(D_T_INT);

    return node;
}

struct ir_node *loop_int_imm(uint32_t value)
{
    struct ir_node *node = ir_imm_int_init((int32_t) value);
    struct ir_imm  *imm  = node->ir;

    imm->type_info.dt    = D_T_INT;
    imm->type_info.bytes = ir_type_size(D_T_INT);

    return node;
}

struct ir_node *loop_operand_node(struct loop_operand o)
{
    return o.imm ? loop_int_imm(o.value) : loop_int_sym(o.sym);
}

void loop_emit_store(struct loop_emitter *e, uint64_t dst, struct ir_node *body)
{
    struct ir_node *store = ir_store_init(loop_int_sym(dst), body);

    /* Same place in the program as the code it replaces, but not
       inside of the blocks this code might be nested in. */
    memcpy(&store->meta, &e->pos->meta, sizeof (store->meta));
    store->meta.block_depth = e->depth;

    loop_insert_before(e->decl, e->pos, store);

    if (!e->first) {
        e->first = store;
    }
}

struct loop_operand loop_emit_bin(struct loop_emitter *e, int op, struct loop_operand l, struct loop_operand r)
{
    int32_t v = 0;

    if (l.imm && r.imm && ir_eval_bin_imm(op, (int32_t) l.value, (int32_t) r.value, &v)) {
        return loop_imm((uint32_t) v);
    }

    uint64_t        idx    = ++sym_max;
    struct ir_node *alloca = ir_alloca_init(D_T_INT, 0, idx);

    alloca->meta.block_depth = 0;

    /* Declarations go to the beginning of the function. */
    loop_insert_before(e->decl, e->decl->body, alloca);

    loop_emit_store(e, idx, ir_bin_init(op, loop_operand_node(l), loop_operand_node(r)));

    return loop_sym(idx);
}

struct loop_operand loop_emit_add(struct loop_emitter *e, struct loop_operand l, struct loop_operand r)
{
    if (l.imm && l.value == 0) { return r; }
    if (r.imm && r.value == 0) { return l; }
    return loop_emit_bin(e, TOK_PLUS, l, r);
}

struct loop_operand loop_emit_mul(struct loop_emitter *e, struct loop_operand l, struct loop_operand r)
{
    if ((l.imm && l.value == 0) || (r.imm && r.value == 0)) { return loop_imm(0); }
    if  (l.imm && l.value == 1) { return r; }
    if  (r.imm && r.value == 1) { return l; }
    return loop_emit_bin(e, TOK_STAR, l, r);
}

struct loop_operand loop_emit_lshr(struct loop_emitter *e, struct loop_operand l, uint32_t k)
{
    if (k == 0) {
        return l;
    }

    if (l.imm) {
        return loop_imm(l.value >> k);
    }

    /* Shift right is arithmetic, the bits it copies from the sign are
       cleared. */
    struct loop_operand shifted = loop_emit_bin(e, TOK_SHR, l, loop_imm(k));

    return loop_emit_bin(e, TOK_BIT_AND, shifted, loop_imm(UINT32_MAX >> k));
}

struct loop_operand loop_emit_lin(struct loop_emitter *e, const struct scev_linear *l)
{
    struct loop_operand acc = loop_imm(l->c0);

    for (int k = 0; k < l->n; ++k) {
        if (l->c[k] == 0) {
            continue;
        }

        acc = loop_emit_add(e, acc, loop_emit_mul(e, loop_imm(l->c[k]), loop_sym(l->atom[k].sym)));
    }

    return acc;
}

/* Halving goes first, so nothing is lost on overflow:

       (m >> 1) * (m - 1) + (m & 1) * ((m - 1) >> 1)

   with logical shifts, since m may not fit in a signed int. For m = 0
   this is 0 too: (0) * (-1) + 0 * (...). */
struct loop_operand loop_emit_triangle(struct loop_emitter *e, struct loop_operand m)
{
    if (m.imm) {
        uint64_t v = m.value;
        return loop_imm((uint32_t) (v * (v - 1) / 2));
    }

    struct loop_operand m1   = loop_emit_bin(e, TOK_MINUS, m, loop_imm(1));
    struct loop_operand half = loop_emit_lshr(e, m, 1);
    struct loop_operand even = loop_emit_mul(e, half, m1);
    struct loop_operand odd  = loop_emit_bin(e, TOK_BIT_AND, m, loop_imm(1));
    struct loop_operand h1   = loop_emit_lshr(e, m1, 1);
    struct loop_operand rest = loop_emit_mul(e, odd, h1);

    return loop_emit_add(e, even, rest);
}
