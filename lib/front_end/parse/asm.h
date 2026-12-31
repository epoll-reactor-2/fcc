/* asm.h - GNU asm statements with operands.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_FRONTEND_PARSE_ASM_H
#define WEAK_COMPILER_FRONTEND_PARSE_ASM_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/** Machine code is emitted without assembler, so asm statement
    with operands is a call of function, which is written in
    assembly language and is assembled by the system assembler:

      asm ("cpuid" : "=a" (a), "=b" (b) : "a" (leaf));

    is

      unsigned long slots[3] = { &a, &b, leaf };
      __fcc_asm_<id>_<n>(slots);

    Slot of output operand and of memory operand keeps its
    address, slot of input register operand keeps its value,
    or address of value, which is bigger than the slot (vector).
    Function loads operands to registers by their constraints,
    executes the template and stores output operands. */

enum asm_operand_kind {
    ASM_OPERAND_REG,
    ASM_OPERAND_MEM,
    ASM_OPERAND_IMM,
    /** Output of condition of flags, `=@ccz`. */
    ASM_OPERAND_FLAG,
    /** SSE register, or its AVX extension, `x` and `v`. */
    ASM_OPERAND_SSE
};

struct asm_operand {
    /** Constraint as written, like "=r" or "+m". */
    char     constraint[32];
    /** Symbolic name `[name]`, or empty. */
    char     name[64];
    bool     output;
    /** Size of the value in bytes. */
    uint64_t size;
    /** Value of immediate operand. */
    int64_t  imm;
};

/** How operand with `constraint` is passed. `is_const` tells,
    whether its expression is an integer constant. */
enum asm_operand_kind asm_operand_kind(const char *constraint, bool is_const);

/** The same for operand `i` of statement. Input with matching
    constraint, like "0", is passed as its output operand. */
enum asm_operand_kind asm_operand_kind_at(const struct asm_operand *ops, uint64_t i, bool is_const);

/** Assembly function `name`, which executes `templ` (AT&T syntax)
    with operands in slots. `clobbers` are comma separated names of
    registers, which template changes. Function returns 0, or number
    of label of `asm goto` starting from 1, which template jumped
    to. Returns 0 and fills `err` if statement is not supported. */
bool asm_thunk_add(
    const char         *name,
    const char         *templ,
    struct asm_operand *ops,
    uint64_t            count,
    const char         *clobbers,
    const char        **labels,
    uint64_t            labels_count,
    char               *err,
    size_t              err_size
);

/** Add definition of function, which generated code calls and no
    library is sure to provide:
    - __atomic builtins, like `__atomic_fetch_add_4`, and fences. Not
      only fcc driver links objects, so libatomic may be missing;
    - SSE intrinsics, like `_mm_setzero_si128`. These are inline
      functions of system headers, whose bodies are not compiled.
    Other names and repeated ones are ignored. */
void asm_helper_add(const char *name);

/** Assembly at file scope: `__asm__ ("...")`. */
void asm_file_add(const char *source);

/** Comma separated labels, which are defined by file scope assembly
    and are not declared global. They are visible in the whole
    translation unit. */
const char *asm_file_labels();

/** Assembly of functions of the parsed unit, empty if there are
    none. Assembler of the driver turns it to object file. */
const char *asm_thunks_text();

void asm_thunks_reset();

#endif // WEAK_COMPILER_FRONTEND_PARSE_ASM_H
