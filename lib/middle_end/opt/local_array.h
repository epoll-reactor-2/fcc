/* local_array.h - Arrays reachable only through their own pointers.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_OPT_LOCAL_ARRAY_H
#define WEAK_COMPILER_MIDDLE_END_OPT_LOCAL_ARRAY_H

#include <stdbool.h>
#include <stdint.h>

struct ir_fn_decl;
struct ir_node;
struct ir_store;

/** How a store computes a pointer into a local array. */
enum local_array_addr {
    LOCAL_ADDR_NONE,
    /** p = a + i, p = i + a, p = a; `*from` is the array. */
    LOCAL_ADDR_ARRAY,
    /** p = q; `*from` is the copied pointer. */
    LOCAL_ADDR_COPY
};

/** Find local arrays of `decl`: one-dimensional `int` arrays, whose
    elements are reached only by dereferencing pointers computed from
    the array itself, see local_array.c. Nothing but `*p`, where `p`
    is a pointer of the array, reads or writes such array: no call,
    no other pointer.

    Must be called before any other function here, once the IR of
    `decl` has changed. */
void local_arrays_collect(struct ir_fn_decl *decl);

/** Release memory used by the analysis. */
void local_arrays_cleanup();

/** Number of elements of `array`, if it is a local one. */
bool local_array_size(uint64_t array, uint64_t *size);

/** Local array the pointer variable `pointer` points into. There is
    at most one, and the pointer is only dereferenced. */
bool local_array_owner(uint64_t pointer, uint64_t *array);

/** Is some element of `array` loaded anywhere in the function? */
bool local_array_is_read(uint64_t array);

/** Form of the pointer computation done by `store`. `*index` is the
    index operand of LOCAL_ADDR_ARRAY, NULL for the array itself. */
enum local_array_addr local_array_address(
    struct ir_store *store,
    uint64_t        *from,
    struct ir_node **index
);

/** Element the pointer is set to by `store`, if this is a constant
    one inside of the array: `p = a + 2`, `p = a`. */
bool local_array_element(struct ir_store *store, uint64_t *array, uint64_t *index);

#endif // WEAK_COMPILER_MIDDLE_END_OPT_LOCAL_ARRAY_H
