/* mem.h - Memory IO functions.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_UTIL_MEM_H
#define WEAK_COMPILER_UTIL_MEM_H

#include <stdint.h>

static inline void write_uint32_le_m(void *addr, uint32_t v)
{
    uint8_t *mem = (uint8_t *) addr;
    mem[0] = (v      ) & 0xFF;
    mem[1] = (v >>  8) & 0xFF;
    mem[2] = (v >> 16) & 0xFF;
    mem[3] = (v >> 24) & 0xFF;
}

static inline void write_uint64_le_m(void *addr, uint64_t v)
{
    uint8_t *mem = (uint8_t *) addr;
    mem[0] = (v      ) & 0xFF;
    mem[1] = (v >>  8) & 0xFF;
    mem[2] = (v >> 16) & 0xFF;
    mem[3] = (v >> 24) & 0xFF;
    mem[4] = (v >> 32) & 0xFF;
    mem[5] = (v >> 40) & 0xFF;
    mem[6] = (v >> 48) & 0xFF;
    mem[7] = (v >> 56) & 0xFF;
}

static inline void write_uint8(void *addr, uint8_t v)
{
    *(uint8_t *) addr = v;
}

#endif // WEAK_COMPILER_UTIL_MEM_H
