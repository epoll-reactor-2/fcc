/* storage.c - Storage for intermediate code variables.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/storage.h"
#include "util/alloc.h"
#include "util/crc32.h"
#include "util/hashmap.h"

static hashmap_t storage;

void ir_storage_init()
{
    hashmap_init(&storage, 512);
}

void ir_storage_reset()
{
    hashmap_destroy(&storage);
}

void ir_storage_push(
    const char     *name,
    int32_t         sym_idx,
    enum data_type  dt,
    uint64_t        ptr_depth,
    struct ir_node *ir
) {
    struct ir_storage_record *record =
        weak_calloc(1, sizeof (struct ir_storage_record));

    record->sym_idx = sym_idx;
    record->dt = dt;
    record->ir = ir;
    record->ptr_depth = ptr_depth;

    hashmap_put(&storage, crc32_string(name), (uint64_t) record);
}

void ir_storage_push_global(
    const char     *name,
    const char     *global,
    enum data_type  dt,
    uint64_t        ptr_depth,
    bool            is_array
) {
    struct ir_storage_record *record =
        weak_calloc(1, sizeof (struct ir_storage_record));

    record->sym_idx = -1;
    record->dt = dt;
    record->ptr_depth = ptr_depth;
    record->global = global;
    record->is_array = is_array;

    hashmap_put(&storage, crc32_string(name), (uint64_t) record);
}

struct ir_storage_record *ir_storage_get(const char *name)
{
    bool ok = 0;
    struct ir_storage_record *got =
        (struct ir_storage_record *) hashmap_get(&storage, crc32_string(name), &ok);

    return ok ? got : NULL;
}