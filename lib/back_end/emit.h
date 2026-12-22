/* emit.h - Code generator.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_EMIT_H
#define WEAK_COMPILER_BACKEND_EMIT_H

#include <stdbool.h>
#include <stdint.h>
struct ir_unit;

void back_end_gen(struct ir_unit *unit);

/** Generate relocatable code for object file instead of
    self-contained program (default):
    - no `_start` stub, `main` is not required,
    - calls of functions, which are not in the unit, become
      relocations, see back_end_relocs(). */
void back_end_set_relocatable(bool relocatable);

/** Call of function, which is defined elsewhere. */
struct back_end_reloc {
    /** Offset in .text of the patched 32-bit field. */
    uint64_t    off;
    int64_t     addend;
    char        sym[128];
};

/** Relocations of the last back_end_gen() call. */
const struct back_end_reloc *back_end_relocs(uint64_t *count);

/** Load of address of object with static storage in .text. */
struct back_end_data_ref {
    /** Offset in .text of the 32-bit displacement. */
    uint64_t off;
    /** Address is read from global offset table. */
    bool     got;
    /** Offset of thread-local object from thread pointer is read
        from global offset table (R_X86_64_GOTTPOFF). */
    bool     tls;
    char     sym[128];
};

/** References to objects of the last back_end_gen() call. */
const struct back_end_data_ref *back_end_data_refs(uint64_t *count);

/** Object, which address is computed by code generator, see
    IR_VA_REGS and IR_VA_STACK. It is not a symbol. */
bool back_end_is_va_object(const char *name);

/** Unit of the last back_end_gen() call. */
const struct ir_unit *back_end_last_unit();

enum back_end_map_kind {
    BACK_END_MAP_PROLOGUE,
    BACK_END_MAP_INSTR,
    BACK_END_MAP_EPILOGUE,
    BACK_END_MAP_END
};

struct back_end_map_entry {
    enum back_end_map_kind kind;
    const char            *fn;
    uint64_t               instr_idx;
    uint64_t               off; /* Offset in .text. */
};

/** Map of the last back_end_gen() call, sorted by offset. */
const struct back_end_map_entry *back_end_map(uint64_t *count);

#endif // WEAK_COMPILER_BACKEND_EMIT_H
