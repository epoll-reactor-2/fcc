/* sym_attr.c - Attributes of symbols.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "util/sym_attr.h"
#include "util/alloc.h"
#include "util/crc32.h"
#include "util/vector.h"
#include <stdlib.h>
#include <string.h>

#define SYM_ATTR_BUCKETS 1024

struct sym_attr_entry {
    char            *name;
    struct sym_attr  attr;
    /* Earlier entry with the same hash of name: index + 1, or 0. */
    uint64_t         chain;
};

static vector_t(struct sym_attr_entry) entries;
static uint64_t                        buckets[SYM_ATTR_BUCKETS];

void sym_attr_reset()
{
    vector_foreach(entries, i) {
        weak_free(vector_at(entries, i).name);
    }
    vector_free(entries);
    memset(buckets, 0, sizeof (buckets));
}

void sym_attr_merge(struct sym_attr *to, const struct sym_attr *from)
{
    if (from->section[0]) {
        memcpy(to->section, from->section, sizeof (to->section));
    }
    if (from->alias[0]) {
        memcpy(to->alias, from->alias, sizeof (to->alias));
    }
    if (from->align > to->align) {
        to->align = from->align;
    }
    if (from->type_align > 0) {
        to->type_align = from->type_align;
    }
    if (from->vector_size > 0) {
        to->vector_size = from->vector_size;
    }
    to->weak   |= from->weak;
    to->hidden |= from->hidden;
    to->used   |= from->used;
}

bool sym_attr_empty(const struct sym_attr *attr)
{
    return !attr->section[0] && !attr->alias[0] && !attr->weak && !attr->hidden && !attr->used;
}

static struct sym_attr_entry *lookup(const char *name)
{
    uint64_t i = buckets[crc32_string(name) % SYM_ATTR_BUCKETS];

    while (i > 0) {
        struct sym_attr_entry *e = &vector_at(entries, i - 1);
        if (!strcmp(e->name, name)) {
            return e;
        }
        i = e->chain;
    }
    return NULL;
}

void sym_attr_put(const char *name, const struct sym_attr *attr)
{
    struct sym_attr_entry *e = lookup(name);

    if (e) {
        sym_attr_merge(&e->attr, attr);
        return;
    }

    uint64_t             *bucket = &buckets[crc32_string(name) % SYM_ATTR_BUCKETS];
    struct sym_attr_entry entry  = {
        .name  = strdup(name),
        .attr  = *attr,
        .chain = *bucket
    };
    vector_push_back(entries, entry);
    *bucket = entries.count;
}

const struct sym_attr *sym_attr_get(const char *name)
{
    struct sym_attr_entry *e = lookup(name);
    return e ? &e->attr : NULL;
}

const struct sym_attr *sym_attr_at(uint64_t i, const char **name)
{
    if (i >= entries.count) {
        return NULL;
    }
    *name = vector_at(entries, i).name;
    return &vector_at(entries, i).attr;
}
