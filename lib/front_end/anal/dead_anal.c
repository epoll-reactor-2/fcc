/* dead_anal.c - Experiments on dead code detection.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* TODO: Design algorithm, evaluate all expressions. */

#include "front_end/anal/anal.h"
#include "front_end/ast/ast.h"
#include "front_end/anal/const.h"
#include "front_end/ast/ast_dump.h"
#include "util/diagnostic.h"
#include "util/unreachable.h"
#include <assert.h>

static void init()
{
    const_init();
}

static void reset()
{
    const_reset();
}

/**********************************************
 **           Tree traversal                 **
 **********************************************/

static void visit(struct ast_node *ast);

static void visit_compound(struct ast_compound *stmt)
{
    const_start_scope();
    for (uint64_t i = 0; i < stmt->size; ++i)
        visit(stmt->stmts[i]);
    const_end_scope();
}

static void visit_fn_decl(struct ast_fn_decl *decl)
{
    struct ast_compound *args = decl->args->ast;
    for (uint64_t i = 0; i < args->size; ++i)
        visit(args->stmts[i]);
    if (decl->body)
        visit(decl->body);
}

static void visit_var_decl(struct ast_node *ast)
{
    const_try_store(ast);
}

/**********************************************
 **         Condition evaluation             **
 **********************************************/

static bool scan_break(struct ast_compound *stmt)
{
    for (uint64_t i = 0; i < stmt->size; ++i)
        if (stmt->stmts[i]->type == AST_BREAK_STMT)
            return 1;

    return 0;
}

static void const_eval_int(struct ast_node *ast)
{
    struct ast_int *__int = ast->ast;

    switch (__int->value) {
    case 0:
        weak_compile_warn(
            ast->line_no,
            ast->col_no,
            "Loop condition will never become true."
        );
        break;
    default:
        /* Only if no break. */
        weak_compile_warn(
            ast->line_no,
            ast->col_no,
            "Loop will never ends."
        );
        break;
    }
}

static void const_eval_bin(struct ast_node *ast)
{
    struct ast_binary *bin = ast->ast;

    if (bin->lhs->type != bin->rhs->type)
        return;

    enum ast_type t = bin->lhs->type;
    switch (t) {
    case AST_INT:
        break;
    case AST_FLOAT:
        /* TODO: float. */
        break;
    default:
        break;
    }
}

static void const_eval(struct ast_node *ast)
{
    enum ast_type t = ast->type;

    if (!is_const_evaluable(ast))
        return;

    printf("Statement on %d:%d is const-evaluable.\n", ast->line_no, ast->col_no);

    switch (t) {
    case AST_INT:
        const_eval_int(ast);
        break;
    case AST_BINARY:
        const_eval_bin(ast);
        break;
    /* TODO: Unary. */
    default:
        break;
    }
}

static void visit_while(struct ast_while *ast)
{
    /* Trivial case is linear scan for `break` instruction. If
       it is here, do not continue. However, this not handle case
       when `break` is nested to some other statement. */
    if (scan_break(ast->body->ast))
        return;

    const_eval(ast->cond);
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
    case AST_SYMBOL: /* Unused. */
    case AST_ARRAY_DECL: /* Unused. */
    case AST_BINARY: /* Unused. */
    case AST_PREFIX_UNARY: /* Unused. */
    case AST_POSTFIX_UNARY: /* Unused. */
    case AST_ARRAY_ACCESS: /* Unused. */
    case AST_MEMBER: /* Unused. */
        break;
    case AST_VAR_DECL:
        visit_var_decl(ast);
        break;
    case AST_COMPOUND_STMT:
        visit_compound(ast->ast);
        break;
    case AST_IF_STMT:
    case AST_SWITCH_STMT:
    case AST_CASE_STMT:
    case AST_CONDITIONAL: /* Fall through. */
        break;
    case AST_FOR_STMT:
        break;
    case AST_WHILE_STMT:
        visit_while(ast->ast);
        break;
    case AST_DO_WHILE_STMT:
        break;
    case AST_RETURN_STMT:
        break;
    case AST_FUNCTION_DECL:
        visit_fn_decl(ast->ast);
        break;
    case AST_FUNCTION_CALL:
        break;
    case AST_IMPLICIT_CAST:
        break;
    default: {
        enum ast_type t = ast->type;
        weak_unreachable("Unknown AST type (%d, %s).", t, ast_type_to_string(t));
    }
    }
}

void ana_dead(struct ast_node *root)
{
    init();
    visit(root);
    ast_dump(stdout, root);
    reset();
}