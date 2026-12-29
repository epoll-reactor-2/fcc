/* lex.c - flex-based lexical analyzer.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/lex/lex.h"
#include "util/alloc.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static tok_array_t tokens = {0};
/* Files mentioned in line markers. Index 0 is the lexed file. */
static vector_t(char *) files = {0};
static uint16_t         current_file = 0;
/* Current value of `#pragma pack` and values saved by push. */
static uint16_t           pack = 0;
static vector_t(uint16_t) pack_stack = {0};

void lex_consume_token(struct token *tok)
{
    tok->file_idx = current_file;
    tok->pack = pack;
    vector_push_back(tokens, *tok);
}

tok_array_t *lex_consumed_tokens()
{
    return &tokens;
}

void lex_init_state()
{
    vector_init(tokens);
    vector_init(files);
    vector_push_back(files, NULL);
    current_file = 0;
    pack = 0;
    vector_clear(pack_stack);
}

void lex_reset_state()
{
    vector_free(tokens);
    vector_foreach(files, i)
        if (vector_at(files, i))
            weak_free(vector_at(files, i));
    vector_free(files);
    vector_free(pack_stack);
    current_file = 0;
    pack = 0;
}

int lex_line_marker(const char *text)
{
    const char *p = strchr(text, '#') + 1;

    while (*p == ' ' || *p == '\t')
        ++p;
    if (!strncmp(p, "line", 4))
        p += 4;

    int line = atoi(p);

    const char *name = strchr(p, '"');
    if (name) {
        const char *end = strrchr(text, '"');
        size_t      len = end > name ? (size_t) (end - name - 1) : 0;
        char       *buf = weak_calloc(len + 1, 1);

        memcpy(buf, name + 1, len);

        current_file = 0;
        vector_foreach(files, i) {
            if (vector_at(files, i) && !strcmp(vector_at(files, i), buf)) {
                current_file = i;
                break;
            }
        }

        if (current_file == 0) {
            vector_push_back(files, buf);
            current_file = files.count - 1;
        } else {
            weak_free(buf);
        }
    }

    /* Newline after the marker increments line number. */
    return line - 1;
}

void lex_pragma(const char *text)
{
    const char *p = strstr(text, "pragma") + 6;

    p += strspn(p, " \t");
    if (strncmp(p, "pack", 4)) {
        return;
    }
    p += 4;
    p += strspn(p, " \t");
    if (*p++ != '(') {
        return;
    }

    /* pack (), pack (n), pack (push), pack (push, n), pack (pop). */
    bool changed = 0;
    while (*p && *p != ')') {
        if (!strncmp(p, "push", 4)) {
            vector_push_back(pack_stack, pack);
            changed = 1;
            p += 4;
        } else if (!strncmp(p, "pop", 3)) {
            if (pack_stack.count > 0) {
                pack = vector_back(pack_stack);
                vector_pop_back(pack_stack);
            }
            changed = 1;
            p += 3;
        } else if (*p >= '0' && *p <= '9') {
            pack = (uint16_t) strtoul(p, (char **) &p, 10);
            changed = 1;
        } else {
            ++p;
        }
    }
    if (!changed) {
        pack = 0;
    }
}

const char *lex_file_name(uint16_t file_idx)
{
    if (file_idx >= files.count)
        return NULL;
    return vector_at(files, file_idx);
}
