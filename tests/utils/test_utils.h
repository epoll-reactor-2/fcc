/* test_utils.h - Assertion functions for testing.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/pipeline.h"
#undef NDEBUG
#include "front_end/lex/lex.h"
#include "front_end/anal/anal.h"
#include "front_end/ast/ast.h"
#include "front_end/ast/ast_dump.h"
#include "front_end/sema/sema.h"
#include "front_end/parse/parse.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/gen.h"
#include "util/diagnostic.h"
#include "util/lexical.h"
#include <assert.h>
#include <dirent.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/stat.h>

#define ASSERT_TRUE(expr)   { fflush(stdout); fflush(stderr); assert((expr)); }
#define ASSERT_FALSE(expr)  { fflush(stdout); fflush(stderr); assert(!(expr)); }
#define ASSERT_EQ(lhs, rhs) { fflush(stdout); fflush(stderr); assert((lhs) == (rhs)); }

#define ASSERT_STREQ(got, expected) do {     \
    int32_t rc = strcmp((got), (expected));  \
    if (rc != 0) {                      \
        int diff_fd_1 = open("/tmp/fcc_diff_1", O_CREAT | O_TRUNC | O_RDWR, 0644); \
        int diff_fd_2 = open("/tmp/fcc_diff_2", O_CREAT | O_TRUNC | O_RDWR, 0644); \
        puts(""); \
        printf("got: %s\n", got); \
        printf("expected: %s\n", expected); \
        write(diff_fd_1, got, strlen(got)); \
        write(diff_fd_2, expected, strlen(expected)); \
        sync(); \
        close(diff_fd_1); \
        close(diff_fd_2); \
        fprintf(stderr, "Strings mismatch:\n"); \
        system("diff --color=always /tmp/fcc_diff_1 /tmp/fcc_diff_2"); \
        exit(1);                        \
    }                                   \
} while(0);

/* Seconds a generated program is given to run. A miscompiled
   program may never reach the exit syscall, and the test suite
   must not hang on it. */
#define __target_exec_timeout 5

extern FILE *yyin;
extern int yylex();
extern int yylex_destroy();

/* Get string represented as comment placed in the very
   beginning of file. For example,
   // A,
   // b,
   // c.
   String "A,\nb,\nc." will be issued in output stream.

   NOTE: Requires opened `yyin` stream.
   NOTE: If `filename` is not null, appends
         it to generate full compiler report. */
void get_init_comment(FILE *in, FILE *out, const char *filename)
{
    char   *line = NULL;
    size_t  len  = 0;
    ssize_t read = 0;

    fseek(in, 0, SEEK_SET);

    while ((read = getline(&line, &len, in)) != -1) {
        if (read <= 2)
            continue;

        if (strncmp(line, "//", 2) == 0) {
            if (filename)
                fprintf(out, "%s: ", filename);

            char *ptr = line + 2;
            while (*ptr != '\n' && *ptr != '\0') {
                fputc(*ptr++, out);
            }
            fputc('\n', out);
        }
    }
    free(line);
    fflush(out);
}

void set_cwd(char cwd[512], const char *tests_dir)
{
    if (!getcwd(cwd, 512))
        weak_unreachable("Cannot get current dir: %s", strerror(errno));

    size_t cwd_len = strlen(cwd);

    snprintf(cwd + cwd_len, 512 - cwd_len, "%s", tests_dir);
}

int compare_with_comment(
    const char *path,
    const char *filename,
    void (*fn)(
        const char * /* path */,
        const char * /* filename */,
        FILE       * /* out_stream */
    )
) {
    int     rc               = 0;
    char   *expected         = NULL;
    char   *generated        = NULL;
    size_t  _                = 0;
    FILE   *expected_stream  = open_memstream(&expected, &_);
    FILE   *generated_stream = open_memstream(&generated, &_);

    if (!setjmp(weak_fatal_error_buf)) {
        fn(path, filename, generated_stream);

        get_init_comment(yyin, expected_stream, NULL);

        fflush(generated_stream);

        /* With FCC_TEST_REGEN=<dir> the generated output is written to
           <dir>/<test input name> instead of being compared. Used to
           regenerate the expected output embedded as a comment in the
           test inputs. */
        const char *regen = getenv("FCC_TEST_REGEN");
        if (regen) {
            /* <dir>/<test suite>/<test input name>, test inputs of
               different suites may share names. */
            char        out[1024]  = {0};
            char        suite[256] = {0};
            const char *end        = strrchr(path, '/');
            const char *begin      = end;

            while (begin && begin > path && begin[-1] != '/')
                --begin;

            if (begin && end > begin)
                snprintf(suite, sizeof (suite) - 1, "%.*s", (int) (end - begin), begin);

            snprintf(out, sizeof (out) - 1, "%s/%s", regen, suite);
            mkdir(out, 0755);
            snprintf(out, sizeof (out) - 1, "%s/%s/%s", regen, suite, filename);
            FILE *f = fopen(out, "w");
            if (f) {
                fputs(generated, f);
                fclose(f);
            }
            goto exit;
        }

        ASSERT_STREQ(generated, expected);
    } else {
        /* Error, will be printed in main. */
        return -1;
    }

exit:
    fclose(expected_stream);
    fclose(generated_stream);
    free(expected);
    free(generated);

    return rc;
}

/* NOTE: `yylex` is opened in gen_tokens() and closed after `callback`
         call. User should not touch this stream in their tests. */
int do_on_each_file(
    const char  *dir,
    int        (*callback)(
        const char */* path */,
        const char */* filename */
    )
) {
    char    cwd     [ 512] = {0};
    char    full_dir[ 512] = {0};
    char    fname   [1024] = {0};
    int     rc             =  0 ;
    DIR    *it             = NULL;
    struct  dirent    *d   = NULL;

    snprintf(full_dir, sizeof (full_dir) - 1, "/inputs/%s", dir);

    set_cwd(cwd, full_dir);

    printf("Opening working directory: %s\n", cwd);

    it = opendir(cwd);
    if (!it)
        weak_unreachable("Cannot open `%s`: %s", cwd, strerror(errno));

    while ((d = readdir(it))) {
        switch (d->d_type) {
        case DT_DIR:
            continue; /* Skip. */
        case DT_REG:
        case DT_LNK:
            break; /* Ok. */
        default:
            weak_unreachable("File or symlink expected as test input.");
        }

        if (strstr(d->d_name, "disabled_") != NULL)
            continue;

        printf("* %s... ", d->d_name);
        fflush(stdout);

        snprintf(fname, sizeof (fname), "%s/%s", cwd, d->d_name);

        weak_set_source_filename(fname);

        if (callback(fname, d->d_name) < 0) {
            rc = -1;
            fclose(yyin);
            yylex_destroy();
            goto exit;
        } else {
            printf("%sSuccess!%s\n", color_green, color_end);
            fflush(stdout);
        }

        fclose(yyin);
        yylex_destroy();
    }

exit:
    closedir(it);
    return rc;
}



void create_dir(const char *name)
{
    struct stat st = {0};
    if (stat(name, &st) == -1) {
        if (mkdir(name, 0777) < 0) {
            perror("mkdir()");
            abort();
        }
    }
}

void cfg_dir(const char *name, char *curr_out_dir)
{
    snprintf(curr_out_dir, 127, "outputs/%s", name);

    create_dir("outputs");
    create_dir(curr_out_dir);
}



/* Depends on flex output state, `lex_consumed_tokens` should
   return tokens for current file opened by lex. */
tok_array_t *gen_tokens(const char *filename)
{
    lex_init_state();

    if (!yyin) yyin = fopen(filename, "r");
    else yyin = freopen(filename, "r", yyin);
    if (yyin == NULL)
        weak_unreachable("Cannot open file `%s`", filename);

    yylex();
    fseek(yyin, 0, SEEK_SET);
    weak_set_source_stream(yyin);

    return lex_consumed_tokens();
}

/** Raw AST could be requested by a front-end test. */
struct ast_node *gen_ast(const char *filename)
{
    tok_array_t *tokens = gen_tokens(filename);
    struct ast_node *ast = parse(tokens->data, tokens->data + tokens->count);
    lex_reset_state();
    return ast;
}

/** Analyzed and lowered AST could be requested by
 *  a middle/back-end test. */
struct ir_unit gen_ir(const char *filename)
{
    struct ast_node *ast = front_end_pipeline(filename);

    struct ir_unit unit = ir_gen(ast);
    ast_node_cleanup(ast);
    return unit;
}
