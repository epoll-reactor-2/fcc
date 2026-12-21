/* parse.c - Test case for parser.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/ast/ast_dump.h"
#include "utils/test_utils.h"

void *diag_error_memstream = NULL;
void *diag_warn_memstream = NULL;

void __parse_test(const char *path, unused const char *filename, FILE *out_stream)
{
    struct ast_node *ast = gen_ast(path);
    ast_dump(out_stream, ast);
    ast_node_cleanup(ast);
}

int parse_test(const char *path, const char *filename)
{
    return compare_with_comment(path, filename, __parse_test);
}

/* Program is expected to be rejected by lexer or parser with
   error written in the comment. */
int parse_error_test(const char *path, unused const char *filename)
{
    char   *err_buf     = NULL;
    size_t  err_buf_len = 0;
    char   *msg         = NULL;
    size_t  msg_len     = 0;
    FILE   *msg_stream  = open_memstream(&msg, &msg_len);
    /* Static due to the `longjmp()` semantics [-Werror=clobbered]. */
    static int rc;

    rc = 0;
    diag_error_memstream = open_memstream(&err_buf, &err_buf_len);

    if (!setjmp(weak_fatal_error_buf)) {
        struct ast_node *ast = gen_ast(path);
        ast_node_cleanup(ast);
        fprintf(stderr, "Expected compile error\n");
        rc = -1;
    } else {
        lex_reset_state();
        fflush(diag_error_memstream);
        get_init_comment(yyin, msg_stream, path);
        if (strcmp(err_buf, msg) != 0) {
            printf("generated error:\n%s", err_buf);
            printf("expected error:\n%s", msg);
            rc = -1;
        }
    }

    fclose(diag_error_memstream);
    diag_error_memstream = NULL;
    fclose(msg_stream);
    free(err_buf);
    free(msg);

    return rc;
}

int main()
{
    if (do_on_each_file("parser", parse_test) < 0)
        return -1;

    return do_on_each_file("parse_errors", parse_error_test);
}
