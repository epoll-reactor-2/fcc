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
      1: Each IR variable is uniquely indexed, scopes only
         define which one the name means. */
void ir_storage_init();
void ir_storage_reset();

/** Names pushed after this call are visible until the end of
    scope, then names hidden by them are visible again. */
void ir_storage_scope_start();
void ir_storage_scope_end();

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