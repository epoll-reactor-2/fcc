/* data_type.h - Definition of data types.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_FRONTEND_LEX_DATA_TYPE_H
#define WEAK_COMPILER_FRONTEND_LEX_DATA_TYPE_H

#include "util/compiler.h"
#include <stdbool.h>

enum data_type {
    D_T_UNKNOWN = 0,
    D_T_FUNC,
    D_T_STRUCT,
    D_T_VOID,
    D_T_INT,
    D_T_CHAR,
    D_T_STRING,
    D_T_FLOAT,
    D_T_BOOL,
    /** Integer types of C beyond `char` and `int`. */
    D_T_UCHAR,
    D_T_SHORT,
    D_T_USHORT,
    D_T_UINT,
    D_T_LONG,
    D_T_ULONG,
    /** Binary64, `float` (D_T_FLOAT) is binary32. */
    D_T_DOUBLE,
    D_T_TOTAL
};

extern int data_type_size[D_T_TOTAL];

/** \return String representation of the token. Don't
            apply free() to the result.
   
    \note   weak_unreachable() called on unknown integer value of dt. */
wur const char *data_type_to_string(enum data_type dt);

/** Integer type (`bool` is not included). */
wur bool data_type_is_integral(enum data_type dt);

/** Unsigned integer type (`bool` is not included). */
wur bool data_type_is_unsigned(enum data_type dt);

/** Integer type, which is not `char` or `int`, like `long`
    or `unsigned`. Code handling them is separated, since
    rest of compiler originally had only `char` and `int`. */
wur bool data_type_is_extended(enum data_type dt);

/** `float` or `double`. */
wur bool data_type_is_float(enum data_type dt);

#endif // WEAK_COMPILER_FRONTEND_LEX_DATA_TYPE_H