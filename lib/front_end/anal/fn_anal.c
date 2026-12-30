/* fn_anal.c - Function analyzer.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/anal/anal.h"
#include "front_end/anal/fn_storage.h"
#include "front_end/ast/ast.h"
#include "front_end/ast/ast_dump.h"
#include "util/diagnostic.h"
#include "util/unreachable.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

/* Last return occurrence context.

   \pre All fields set to 0 at the start
        of each function. */
static struct {
    uint32_t line_no;
    uint32_t col_no;
    bool     occurred;
    /* Function calls one, which never returns. */
    bool     diverges;
} last_ret = {0};

static fn_storage_t fn_storage;
/* Translation unit, which is a part of program, may have no main(). */
extern bool         ana_whole_program;

static void fn_anal_storage_init()
{
    memset(&last_ret, 0, sizeof (last_ret));
    fn_storage_init(&fn_storage);
}

static void fn_anal_storage_reset()
{
    fn_storage_free(&fn_storage);
}

/* \note Interesting in this context things are only in the
         conditional and iteration statements body, not in
         the conditions. */
static void visit(struct ast_node *ast);

static void visit_compound(struct ast_node *ast)
{
    struct ast_compound *stmt = ast->ast;
    for (uint64_t i = 0; i < stmt->size; ++i) {
        visit(stmt->stmts[i]);
    }
}

static void visit_if(struct ast_node *ast)
{
    struct ast_if *stmt = ast->ast;
    visit(stmt->body);
    if (stmt->else_body) {
        visit(stmt->else_body);
    }
}

static void visit_for(struct ast_node *ast)
{
    struct ast_for *stmt = ast->ast;
    visit(stmt->body);
}

static void visit_while(struct ast_node *ast)
{
    struct ast_while *stmt = ast->ast;
    visit(stmt->body);
}

static void visit_do_while(struct ast_node *ast)
{
    struct ast_do_while *stmt = ast->ast;
    visit(stmt->body);
}

static void visit_switch(struct ast_node *ast)
{
    struct ast_switch *stmt = ast->ast;
    visit(stmt->cases);
}

static void visit_case(struct ast_node *ast)
{
    struct ast_case *stmt = ast->ast;
    visit(stmt->body);
}

static void visit_return(struct ast_node *ast)
{
    struct ast_ret *stmt = ast->ast;
    if (stmt->op) {
        visit(stmt->op);
        last_ret.line_no = ast->line_no;
        last_ret.col_no = ast->col_no;
        last_ret.occurred = true;
    }
}

static void visit_fn_decl(struct ast_node *ast)
{
    struct ast_fn_decl *decl = ast->ast;
    fn_storage_push(&fn_storage, decl->name, decl);
    /* Prototype. */
    if (!decl->body)
        return;
    /* Returns of previous function don't matter. */
    memset(&last_ret, 0, sizeof (last_ret));
    /* Don't need to analyze arguments though. */
    visit(decl->body);

    uint32_t line_no = last_ret.line_no;
    uint32_t col_no = last_ret.col_no;

    bool is_void = decl->data_type == D_T_VOID && decl->ptr_depth == 0;

    if (last_ret.occurred && is_void) {
        fn_anal_storage_reset();
        weak_compile_error(
            line_no, col_no,
            "Cannot return value from void function"
        );
    }

    /* Reaching the end of main() returns 0 (C11, 5.1.2.2.3). */
    /* E.g. switch, which only has `default: unreachable()`. */
    if (!last_ret.occurred && !last_ret.diverges && !is_void && strcmp(decl->name, "main")) {
        fn_anal_storage_reset();
        weak_compile_error(
            ast->line_no, ast->col_no,
            "Expected return value"
        );
    }
}

static void visit_fn_call(struct ast_node *ast)
{
    struct ast_fn_call  *stmt      = ast->ast;
    struct ast_compound *call_args = stmt->args->ast;

    /* Call through pointer: parameters are not known. */
    if (stmt->callee) {
        visit(stmt->callee);
        for (uint64_t i = 0; i < call_args->size; ++i)
            visit(call_args->stmts[i]);
        return;
    }

    /* __builtin_unreachable() is abort() too. */
    if (!strcmp(stmt->name, "abort") || !strcmp(stmt->name, "exit")) {
        last_ret.diverges = true;
    }

    struct ast_fn_decl  *fn        = fn_storage_lookup(&fn_storage, stmt->name);
    struct ast_compound *fn_args   = fn->args->ast;

    if (call_args->size < fn_args->size ||
        (call_args->size > fn_args->size && !fn->variadic)) {
        fn_anal_storage_reset();
        weak_compile_error(
            ast->line_no,
            ast->col_no,
            "Arguments size mismatch: %u got, but %u expected",
            call_args->size,
            fn_args->size
        );
    }

    for (uint64_t i = 0; i < call_args->size; ++i) {
        visit(call_args->stmts[i]);
    }
}

static void visit_cast(struct ast_node *ast)
{
    struct ast_implicit_cast *cast = ast->ast;
    visit(cast->body);
}

static void visit_node(struct ast_node *ast);

/* Diagnostics refer to the file of visited node. */
static void visit(struct ast_node *ast)
{
    const char *file = weak_source_filename();
    if (ast->file)
        weak_set_source_filename(ast->file);
    visit_node(ast);
    weak_set_source_filename(file);
}

static void visit_node(struct ast_node *ast)
{
    assert(ast);

    switch (ast->type) {
    case AST_CHAR: /* Unused. */
    case AST_INT: /* Unused. */
    case AST_FLOAT: /* Unused. */
    case AST_STRING: /* Unused. */
    case AST_BOOL: /* Unused. */
    case AST_STRUCT_DECL: /* Unused. */
    case AST_BREAK_STMT: /* Unused. */
    case AST_GOTO_STMT: /* Unused. */
    case AST_LABEL_STMT: /* Unused. */
    case AST_CONTINUE_STMT: /* Unused. */
    case AST_VAR_DECL: /* Unused. */
    case AST_SYMBOL: /* Unused. */
    case AST_ARRAY_DECL: /* Unused. */
    case AST_BINARY: /* Unused. */
    case AST_PREFIX_UNARY: /* Unused. */
    case AST_POSTFIX_UNARY: /* Unused. */
    case AST_ARRAY_ACCESS: /* Unused. */
    case AST_MEMBER: /* Unused. */
    case AST_CONDITIONAL: /* Unused. */
        break;
    case AST_SWITCH_STMT:
        visit_switch(ast);
        break;
    case AST_CASE_STMT:
        visit_case(ast);
        break;
    case AST_COMPOUND_STMT:
        visit_compound(ast);
        break;
    case AST_IF_STMT:
        visit_if(ast);
        break;
    case AST_FOR_STMT:
        visit_for(ast);
        break;
    case AST_WHILE_STMT:
        visit_while(ast);
        break;
    case AST_DO_WHILE_STMT:
        visit_do_while(ast);
        break;
    case AST_RETURN_STMT:
        visit_return(ast);
        break;
    case AST_FUNCTION_DECL:
        visit_fn_decl(ast);
        break;
    case AST_FUNCTION_CALL:
        visit_fn_call(ast);
        break;
    case AST_IMPLICIT_CAST:
        visit_cast(ast);
        break;
    default: {
        enum ast_type t = ast->type;
        weak_unreachable("Unknown AST type (%d, %s).", t, ast_type_to_string(t));
    }
    }
}

static void ana_fn_post()
{
    if (ana_whole_program && fn_storage_lookup(&fn_storage, "main") == NULL) {
        fn_anal_storage_reset();
        weak_compile_error(0, 0, "No 'main()' function");
    }
}

void ana_fn(struct ast_node *root)
{
    fn_anal_storage_init();
    visit(root);
    ana_fn_post();
    fn_anal_storage_reset();
}