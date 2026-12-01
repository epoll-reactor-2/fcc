/* regalloc.h - Register allocator.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_REGALLOC_H
#define WEAK_COMPILER_MIDDLE_REGALLOC_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

struct ir_unit;
struct ir_fn_decl;

/** Theoretically possible number of variables in a function. */
#define IR_REG_MAX_VARS   512
/** Theoretically possible number of hardware registers of
    one class. */
#define IR_REG_MAX_REGS    32

/** Number of scratch registers of each class the allocator is
    allowed to use to reload spilled variables.

    The caller must keep that many registers of each class free
    on top of the `int_regs` / `float_regs` it grants for
    variables. A statement needing more reloads than this (a
    call with many spilled arguments, for instance) keeps the
    remaining operands in memory, which the code generator
    addresses directly. */
#define IR_REG_SCRATCH      3

/** Register class a variable belongs to. */
enum ir_reg_class {
    IR_REG_CLASS_INT,
    IR_REG_CLASS_FLOAT
};

/** Allocation decision for one IR variable (`t<idx>`). */
struct ir_reg_var {
    /** Variable occurs in the function being allocated. */
    bool              used;
    /** Variable can never be kept in a register: its address is
        taken, it is an array or an aggregate, or its width is
        not directly representable in a register without extra
        truncation on every assignment. */
    bool              memory_only;
    /** Register candidate which did not get a color. Its uses
        are surrounded by explicit reload (IR_POP) and spill
        (IR_PUSH) instructions. */
    bool              spilled;
    enum ir_reg_class class;
    /** Virtual register number in [0, {int,float}_regs), or -1
        when the variable lives in memory. */
    int               reg;
    /** Width in bytes of the stack slot. */
    uint64_t          bytes;
    /** Live interval, in positions of the function body list.
        Loops are accounted for: an interval crossing a back
        edge covers the whole loop. */
    int               start;
    int               end;
    /** Static number of references, weighted by loop depth.
        Drives the spill heuristic. */
    uint64_t          weight;
};

/** Result of register allocation of a single function. */
struct ir_reg_alloc {
    struct ir_reg_var vars[IR_REG_MAX_VARS];
    /** Highest used variable index plus one. */
    uint64_t          vars_count;
    /** Number of registers of each class granted for variables. */
    uint64_t          int_regs;
    uint64_t          float_regs;
    /** Virtual registers actually written by the function,
        scratch registers included. Bit `i` stands for virtual
        register `i`. The code generator saves exactly those in
        the prologue. */
    uint32_t          int_used;
    uint32_t          float_used;
    /** Number of inserted IR_PUSH / IR_POP instructions. */
    uint64_t          spills;
    uint64_t          reloads;
};

/** Perform register allocation over the whole unit.

    \param int_regs     Number of hardware integer registers
                        available for variables.
    \param float_regs   Number of hardware floating point
                        registers available for variables.

    \note Both counts exclude the IR_REG_SCRATCH registers of
          each class reserved for reload code. */
void ir_reg_alloc(struct ir_unit *unit, uint64_t int_regs, uint64_t float_regs);

/** Perform register allocation of a single function.

    Allocation is done per function, so a function evaluating
    shallow expressions can be given more registers than one
    which needs most of them for intermediate results. */
void ir_reg_alloc_fn(struct ir_fn_decl *fn, uint64_t int_regs, uint64_t float_regs);

/** Allocation result of \c fn, or NULL if it was not allocated.

    \note Valid until the next ir_reg_alloc() call. */
const struct ir_reg_alloc *ir_reg_alloc_info(struct ir_fn_decl *fn);

/** Drop every allocation result. Called by ir_reg_alloc(). */
void ir_reg_alloc_reset();

/** Print live intervals and allocation decisions. */
void ir_reg_alloc_dump(FILE *stream, struct ir_fn_decl *fn);

#endif // WEAK_COMPILER_MIDDLE_REGALLOC_H
