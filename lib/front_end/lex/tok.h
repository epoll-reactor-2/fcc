/* tok.h - Definition of token.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_FRONTEND_LEX_TOK_H
#define WEAK_COMPILER_FRONTEND_LEX_TOK_H

#include "front_end/lex/tok_type.h"
#include "util/compiler.h"
#include <stdbool.h>
#include <stdint.h>

struct token {
    char            *data;
    enum token_type  type;
    uint32_t         line_no;
    uint32_t         col_no;
    /** Source file of preprocessed input, see lex_file_name().
        0 is the lexed file itself. */
    uint16_t         file_idx;
    /** Alignment limit set by `#pragma pack`, 0 if there is none. */
    uint16_t         pack;
};

wur bool tok_is(const struct token *tok, char symbol);

#endif // WEAK_COMPILER_FRONTEND_LEX_TOK_H