/* data_type.c - Definition of data types.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/lex/data_type.h"
#include "util/unreachable.h"

/* extern */ int data_type_size[D_T_TOTAL] = {
    [D_T_UNKNOWN] = -1,
    [D_T_FUNC]    = -1,
    [D_T_STRUCT]  =  0,
    [D_T_VOID]    =  0,
    [D_T_INT]     =  4,
    [D_T_CHAR]    =  1,
    [D_T_STRING]  = -1,
    [D_T_FLOAT]   =  4,
    [D_T_BOOL]    =  1,
    [D_T_UCHAR]   =  1,
    [D_T_SHORT]   =  2,
    [D_T_USHORT]  =  2,
    [D_T_UINT]    =  4,
    [D_T_LONG]    =  8,
    [D_T_ULONG]   =  8,
    [D_T_DOUBLE]  =  8
};

const char *data_type_to_string(enum data_type dt)
{
    switch (dt) {
    case D_T_UNKNOWN: return "unknown";
    case D_T_VOID:    return "void";
    case D_T_INT:     return "int";
    case D_T_FLOAT:   return "float";
    case D_T_CHAR:    return "char";
    case D_T_BOOL:    return "boolean";
    case D_T_STRING:  return "string";
    case D_T_STRUCT:  return "struct";
    case D_T_UCHAR:   return "unsigned char";
    case D_T_SHORT:   return "short";
    case D_T_USHORT:  return "unsigned short";
    case D_T_UINT:    return "unsigned int";
    case D_T_LONG:    return "long";
    case D_T_ULONG:   return "unsigned long";
    case D_T_DOUBLE:  return "double";
    default:
        weak_unreachable("Unknown data type (numeric: %d).", dt);
    }
}

bool data_type_is_integral(enum data_type dt)
{
    return dt == D_T_CHAR || dt == D_T_INT || data_type_is_extended(dt);
}

bool data_type_is_unsigned(enum data_type dt)
{
    return dt == D_T_UCHAR || dt == D_T_USHORT || dt == D_T_UINT || dt == D_T_ULONG;
}

bool data_type_is_extended(enum data_type dt)
{
    switch (dt) {
    case D_T_UCHAR:
    case D_T_SHORT:
    case D_T_USHORT:
    case D_T_UINT:
    case D_T_LONG:
    case D_T_ULONG:
        return 1;
    default:
        return 0;
    }
}
bool data_type_is_float(enum data_type dt)
{
    return dt == D_T_FLOAT || dt == D_T_DOUBLE;
}
