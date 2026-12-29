/* parse.h - Syntax analyzer.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_FRONTEND_PARSE_PARSE_H
#define WEAK_COMPILER_FRONTEND_PARSE_PARSE_H

#include "front_end/lex/tok.h"
#include "util/compiler.h"
#include <stdbool.h>

struct ast_node;

/** Type of L"..." elements: unsigned short instead of int. */
void parse_set_short_wchar(bool on);

wur struct ast_node *parse(const struct token *begin, const struct token *end);

#endif // WEAK_COMPILER_FRONTEND_PARSE_PARSE_H