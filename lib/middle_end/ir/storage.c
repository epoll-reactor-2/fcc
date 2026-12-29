/* storage.c - Storage for intermediate code variables.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/storage.h"
#include "util/alloc.h"
#include "util/crc32.h"
#include "util/hashmap.h"
#include "util/vector.h"

static hashmap_t storage;

/* Name pushed in the current function with the record, which it
   hides (0 if there is none). */
struct hidden_record {
    uint64_t hash;
    uint64_t record;
};

static vector_t(struct hidden_record) hidden;
/* Count of `hidden` at the start of each open scope. */
static vector_t(uint64_t)             scopes;

void ir_storage_init()
{
    hashmap_init(&storage, 512);
    vector_clear(hidden);
    vector_clear(scopes);
}

void ir_storage_reset()
{
    hashmap_destroy(&storage);
    vector_free(hidden);
    vector_free(scopes);
}

void ir_storage_scope_start()
{
    vector_push_back(scopes, hidden.count);
}

void ir_storage_scope_end()
{
    uint64_t mark = vector_back(scopes);

    while (hidden.count > mark) {
        struct hidden_record *h = &vector_back(hidden);
        if (h->record) {
            hashmap_put(&storage, h->hash, h->record);
        } else {
            hashmap_remove(&storage, h->hash);
        }
        vector_pop_back(hidden);
    }
    vector_pop_back(scopes);
}

static void storage_put(const char *name, struct ir_storage_record *record)
{
    bool                 ok = 0;
    struct hidden_record h  = { .hash = crc32_string(name) };
    uint64_t             v  = hashmap_get(&storage, h.hash, &ok);

    h.record = ok ? v : 0;
    vector_push_back(hidden, h);
    hashmap_put(&storage, h.hash, (uint64_t) record);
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

    storage_put(name, record);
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

    storage_put(name, record);
}

struct ir_storage_record *ir_storage_get(const char *name)
{
    bool ok = 0;
    struct ir_storage_record *got =
        (struct ir_storage_record *) hashmap_get(&storage, crc32_string(name), &ok);

    return ok ? got : NULL;
}