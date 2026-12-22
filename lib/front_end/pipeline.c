/* pipeline.c - Whole frontend pipeline.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/pipeline.h"
#include "front_end/anal/anal.h"
#include "front_end/ast/ast.h"
#include "front_end/lex/lex.h"
#include "front_end/parse/parse.h"
#include "front_end/sema/sema.h"
#include "util/diagnostic.h"

extern FILE *yyin;
extern int yylex();
extern int yylex_destroy();

static tok_array_t *front_end_pipeline_tokens(const char *filename)
{
    lex_init_state();

    if (!yyin) {
        yyin = fopen(filename, "r");
    } else {
        yyin = freopen(filename, "r", yyin);
    }
    if (yyin == NULL) {
        weak_unreachable("Cannot open file `%s`", filename);
    }

    weak_set_source_filename(filename);
    weak_set_source_stream(yyin);
    yylex();
    fseek(yyin, 0, SEEK_SET);

    return lex_consumed_tokens();
}

static struct ast_node *front_end_pipeline_ast(const tok_array_t *tokens)
{
    struct ast_node *ast = parse(tokens->data, tokens->data + tokens->count);

    sema_lower(&ast);
    ana_var_usage(ast);
    sema_type(&ast);
    ana_fn(ast);
    ana_type(ast);

    return ast;
}

wur struct ast_node *front_end_pipeline(const char *filename)
{
    tok_array_t *tokens = front_end_pipeline_tokens(filename);
    struct ast_node *ast = front_end_pipeline_ast(tokens);
    lex_reset_state();
    return ast;
}
