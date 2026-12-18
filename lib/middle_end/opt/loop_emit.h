/* loop_emit.h - Generation of integer code for loop transformations.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_OPT_LOOP_EMIT_H
#define WEAK_COMPILER_MIDDLE_END_OPT_LOOP_EMIT_H

#include <stdbool.h>
#include <stdint.h>

struct ir_fn_decl;
struct ir_node;
struct scev_linear;

/** Operand of generated code: immediate or variable. */
struct loop_operand {
    bool     imm;
    uint32_t value;
    uint64_t sym;
};

static inline struct loop_operand loop_imm(uint32_t v)
{
    return (struct loop_operand) { .imm = 1, .value = v };
}

static inline struct loop_operand loop_sym(uint64_t s)
{
    return (struct loop_operand) { .imm = 0, .sym = s };
}

/** Code is put in front of `pos`. */
struct loop_emitter {
    struct ir_fn_decl *decl;
    struct ir_node    *pos;
    /* Block depth of the emitted code, see struct meta. */
    uint64_t           depth;
    /* First emitted statement. */
    struct ir_node    *first;
};

/** Prepare generation of new variables in `decl`. */
void loop_emit_begin(struct ir_fn_decl *decl);

struct ir_node *loop_int_sym(uint64_t idx);
struct ir_node *loop_int_imm(uint32_t value);
struct ir_node *loop_operand_node(struct loop_operand o);

/** New variable, not declared anywhere. */
uint64_t loop_emit_fresh(void);
/** Variables created after loop_emit_mark() are forgotten by
    loop_emit_rewind(), their numbers are given out again. */
uint64_t loop_emit_mark(void);
void loop_emit_rewind(uint64_t mark);

/** Put `ir` before `pos`. */
void loop_insert_before(struct ir_fn_decl *decl, struct ir_node *pos, struct ir_node *ir);

/** dst = body. */
void loop_emit_store(struct loop_emitter *e, uint64_t dst, struct ir_node *body);

/** New variable holding `l op r`, or an immediate if both operands
    are immediates. */
struct loop_operand loop_emit_bin(struct loop_emitter *e, int op, struct loop_operand l, struct loop_operand r);
struct loop_operand loop_emit_add(struct loop_emitter *e, struct loop_operand l, struct loop_operand r);
struct loop_operand loop_emit_mul(struct loop_emitter *e, struct loop_operand l, struct loop_operand r);

/** Logical (unsigned) shift right by a constant. */
struct loop_operand loop_emit_lshr(struct loop_emitter *e, struct loop_operand l, uint32_t k);

/** Value of a linear expression over invariants. Atoms of start
    values are taken as the variables themselves. */
struct loop_operand loop_emit_lin(struct loop_emitter *e, const struct scev_linear *l);

/** m * (m - 1) / 2 modulo 2^32, for m taken as unsigned. */
struct loop_operand loop_emit_triangle(struct loop_emitter *e, struct loop_operand m);

#endif // WEAK_COMPILER_MIDDLE_END_OPT_LOOP_EMIT_H
