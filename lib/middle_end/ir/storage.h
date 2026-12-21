/* storage.h - Storage for intermediate code variables.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_IR_STORAGE_H
#define WEAK_COMPILER_MIDDLE_END_IR_STORAGE_H

#include "front_end/lex/data_type.h"
#include "util/compiler.h"
#include <stdint.h>

/** This IR storage mapping variable name to its IR index.

    Preconditions
      1: Types are checked during analysis.
    Operations
      1: Push variable index (number) assicoated with its textual name (string).
      2: Get variable index (number) by string.

    \note
      1: There is no scope separation as in front-end
         AST storage, so it does not make sense to go this way
         since each IR variable is uniquely indexed. */
void ir_storage_init();
void ir_storage_reset();

struct ir_storage_record {
    int32_t         sym_idx;
    enum data_type  dt;
    uint64_t        ptr_depth;
    /** Allocated inside internal hashmap. Not needed to free. */
    struct ir_node *ir;
    /** Name of object with static storage, which is visible
        under this name inside function (static local or
        extern declaration), NULL for local variables. */
    const char     *global;
    bool            is_array;
};

/** Name inside function refers to object with static storage. */
void ir_storage_push_global(
    const char     *name,
    const char     *global,
    enum data_type  dt,
    uint64_t        ptr_depth,
    bool            is_array
);

void ir_storage_push(
    const char     *name,
    int32_t         sym_idx,
    enum data_type  dt,
    uint64_t        ptr_depth,
    struct ir_node *ir
);

wur struct ir_storage_record *ir_storage_get(const char *name);

#endif // WEAK_COMPILER_MIDDLE_END_IR_STORAGE_H