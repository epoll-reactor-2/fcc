/* emit.h - Code generator.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_EMIT_H
#define WEAK_COMPILER_BACKEND_EMIT_H

#include <stdint.h>
struct ir_unit;

void back_end_gen(struct ir_unit *unit);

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
