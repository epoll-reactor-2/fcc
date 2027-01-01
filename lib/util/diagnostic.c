/* diagnostic.c - Diagnostics engine.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "util/diagnostic.h"
#include "util/alloc.h"
#include "util/lexical.h"
#include "util/compiler.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

jmp_buf weak_fatal_error_buf;

extern void *diag_error_memstream;
extern void *diag_warn_memstream;

/* File, which diagnostics refer to. Names are interned, so
   pointers to them can be stored by AST nodes and stay valid
   for the whole program lifetime. */
static const char *active_filename;
/* Stream with contents of `stream_filename`. Used to show source
   lines of lexed file itself (which may be not a regular file). */
static FILE       *active_stream;
static const char *stream_filename;
/* Last file opened to show source lines of other files, like
   #include dependencies of preprocessed input. */
static FILE       *cached_stream;
static const char *cached_filename;

static char      **interned;
static uint64_t    interned_count;

static struct diag_config config = {
    .ignore_warns  = 1,
    .show_location = 0
};

void weak_diag_set_config(struct diag_config *new_config)
{
    memcpy(&config, new_config, sizeof (config));
}

const char *weak_intern_filename(const char *filename)
{
    if (!filename) {
        return NULL;
    }

    /* AST nodes keep interned names, this is called for each of
       them. Names are compared only if the pointer is not known. */
    if (filename == active_filename) {
        return active_filename;
    }

    for (uint64_t i = 0; i < interned_count; ++i) {
        if (interned[i] == filename) {
            return interned[i];
        }
    }

    for (uint64_t i = 0; i < interned_count; ++i) {
        if (!strcmp(interned[i], filename)) {
            return interned[i];
        }
    }

    char **grown = weak_realloc(interned, (interned_count + 1) * sizeof (char *));
    interned = grown;
    interned[interned_count] = strdup(filename);
    return interned[interned_count++];
}

void weak_set_source_filename(const char *filename)
{
    active_filename = weak_intern_filename(filename);
}

const char *weak_source_filename()
{
    return active_filename;
}

void weak_set_source_stream(FILE *stream)
{
    active_stream   = stream;
    stream_filename = active_filename;
}

/* Stream to read source lines of active file from. */
static FILE *source_stream()
{
    if (active_filename == stream_filename) {
        return active_stream;
    }

    if (!active_filename) {
        return NULL;
    }

    if (active_filename == cached_filename) {
        return cached_stream;
    }

    if (cached_stream) {
        fclose(cached_stream);
    }

    cached_filename = active_filename;
    cached_stream   = fopen(active_filename, "r");
    return cached_stream;
}

static noreturn void weak_terminate_compilation()
{
    longjmp(weak_fatal_error_buf, 1);
    __builtin_trap(); /* Just to be sure that we will never get there. */
}



really_inline static void replace_newline(char *buf)
{
    while (*buf) {
        if (*buf == '\n') {
            *buf = ' ';
        }
        ++buf;
    }
}

static void flush(char *buf, bool is_error)
{
    FILE *out_stream = is_error
        ? diag_error_memstream ?: stdout
        : diag_warn_memstream  ?: stdout;

    fputs(buf, out_stream);
    fflush(out_stream);
}

/* There is warning
    | warning: ' ' flag used with ‘%u’ gnu_printf format [-Wformat=]
   "| % 6lu: %s\n"
   ^~~~~~~~~~~~~~~

   After some research we know, that this issue is implementation detail
   of printf() when printing unsigned values. This behaviour can differ
   on Linux and other POSIX systems. I use Linux, so I don't care.
   */
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wformat"
/* Returns false if file has no line `line_no`, so nothing is printed. */
static bool print_file_range(FILE *stream, uint64_t line_no, uint64_t col_no, char *err_buf, uint64_t range, bool is_error)
{
    fseek(stream, 0, SEEK_SET);

    /* First line to show. Careful with unsigned underflow when
       the diagnostic is within the first `range` lines. */
    uint64_t start        = line_no > range ? line_no - range : 1;
    uint64_t curr_line_no =  1;
    char     buf[4096]    = {0};

    for (uint64_t i = 1; i < start && fgets(buf, sizeof (buf), stream) != NULL; ++i) {
        ++curr_line_no;
    }

    char     report[16384] = {0};
    uint64_t w             =  0;
    uint64_t line_max      =  0;

    char *msg_color = is_error ? color_red : color_yellow;
    char *line_color = color_purple;

    if (active_filename) {
        w += sprintf(report + w, "%s%s:%lu:%lu:%s\n", msg_color, active_filename, line_no, col_no, color_end);
    }

#define DO() \
        { replace_newline(buf); \
          uint64_t written = sprintf(report + w, "%s|%s %s% 6lu:%s %s\n", msg_color, color_end, line_color, curr_line_no++, color_end, buf); \
          \
          if (line_max < strlen(buf) + 7) \
              line_max = strlen(buf) + 7; \
          \
          w += written; }

#define GET() fgets(buf, sizeof (buf), stream)

    /* Before. */
    for (uint64_t i = start; i < line_no && GET() != NULL; ++i)
        DO()

    /* Error/warning line. */
    bool found = 0;
    for (uint64_t i = line_no; i <= line_no && GET() != NULL; ++i) {
        found = 1;
        DO()

        w += sprintf(report + w, "%s|%s        %-*s%s^%s\n", msg_color, color_end, (int) col_no, " ", msg_color, color_end);
        w += sprintf(report + w, "%s|        %s%s\n", msg_color, err_buf, color_end);
        w += sprintf(report + w, "%s|%s\n", msg_color, color_end);
    }

    /* After. */
    for (uint64_t i = line_no + 1; i <= line_no + range && GET() != NULL; ++i)
        DO()

    if (found) {
        flush(report, is_error);
    }
    return found;

#undef GET
#undef DO
}
#pragma GCC diagnostic pop /* -Wformat */



static void weak_compile_diag(uint32_t line_no, uint32_t col_no, const char *fmt, va_list args, bool is_error)
{
    if (!is_error && config.ignore_warns) {
        return;
    }

    FILE *stream = is_error
        ? (diag_error_memstream ?: stderr)
        : (diag_warn_memstream  ?: stderr);

    char buf[8192] = {0};
    vsnprintf(buf, sizeof (buf), fmt, args);

    FILE *source = config.show_location && line_no != 0
        ? source_stream()
        : NULL;

    if (!source || !print_file_range(source, line_no, col_no, buf, 3, is_error)) {
        fprintf(stream, "%s: %c<%u:%u>: %s",
            active_filename,
            is_error ? 'E' : 'W',
            line_no,
            col_no,
            buf);
        fputc('\n', stream);
        fflush(stream);
    }
}

void weak_compile_error(uint32_t line_no, uint32_t col_no, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    weak_compile_diag(line_no, col_no, fmt, args, true);
    va_end(args);
    weak_terminate_compilation();
}

void weak_compile_warn(uint32_t line_no, uint32_t col_no, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    weak_compile_diag(line_no, col_no, fmt, args, false);
    va_end(args);
}

static void weak_driver_message(const char *prog, const char *color, const char *label, const char *fmt, va_list args)
{
    static bool atty = 0;
    weak_do_once({
        atty = isatty(STDERR_FILENO);
    });
    #define color(c) (atty ? (c) : "")

    fprintf(stderr, "%s: %s%s:%s ", prog, color(color), label, color(color_end));
    vfprintf(stderr, fmt, args);
    fputc('\n', stderr);
    exit(1);
}

noreturn void weak_driver_fatal(const char *prog, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    weak_driver_message(prog, color_red, "fatal error", fmt, args);
    va_end(args);
    exit(1);
}

void weak_driver_warning(const char *prog, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    weak_driver_message(prog, color_purple, "warning", fmt, args);
    va_end(args);
}
