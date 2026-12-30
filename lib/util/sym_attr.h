/* sym_attr.h - Attributes of symbols.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_UTIL_SYM_ATTR_H
#define WEAK_COMPILER_UTIL_SYM_ATTR_H

#include <stdbool.h>
#include <stdint.h>

/** GNU attributes, which describe symbol of object file rather
    than the declared entity itself:

      int x __attribute__ ((section ("list"), aligned (4)));
      void f(void) __attribute__ ((weak, alias ("g")));

    Parser collects them, code generator applies them by name of
    symbol. Attributes of all declarations of symbol are merged,
    as `void f(void) __attribute__ ((weak)); void f(void) {}`
    defines weak function. */
struct sym_attr {
    /** Section, or empty string for the default one. */
    char     section[128];
    /** Symbol, which this one is another name of, or empty string. */
    char     alias[128];
    /** Value of `aligned`, 0 if there is none. */
    uint64_t align;
    /** Alignment of type of defined object, 0 if it is not known. */
    uint64_t type_align;
    /** Value of `vector_size` in bytes, 0 if there is none. It is
        applied to declared type by parser. */
    uint64_t vector_size;
    bool     weak;
    bool     hidden;
    /** Static function or object is kept, even if it is not
        referenced. */
    bool     used;
};

/** Forget all symbols. */
void sym_attr_reset();

/** Add attributes `from` to ones of `to`. */
void sym_attr_merge(struct sym_attr *to, const struct sym_attr *from);

/** Whether there is something, except of alignments. */
bool sym_attr_empty(const struct sym_attr *attr);

/** Add attributes to symbol `name`. */
void sym_attr_put(const char *name, const struct sym_attr *attr);

/** \return Attributes of symbol, or NULL. */
const struct sym_attr *sym_attr_get(const char *name);

/** Symbols with attributes in order of their declaration.
    \return NULL if there is no symbol `i`. */
const struct sym_attr *sym_attr_at(uint64_t i, const char **name);

#endif // WEAK_COMPILER_UTIL_SYM_ATTR_H
