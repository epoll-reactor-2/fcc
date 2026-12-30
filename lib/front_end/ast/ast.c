/* ast.c - All AST statements.
 * Copyright (C) 2022-2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/ast/ast.h"
#include "util/alloc.h"
#include "util/diagnostic.h"
#include "util/unreachable.h"
#include <stdio.h>
#include <string.h>


const char *ast_storage_to_string(enum ast_storage_class storage)
{
    switch (storage) {
    case AST_STORAGE_STATIC: return "static";
    case AST_STORAGE_EXTERN: return "extern";
    default:                 return "";
    }
}


/**********************************************
 **              Array access                **
 **********************************************/
struct ast_node *ast_array_access_init(char *name, struct ast_node *indices, uint32_t line_no, uint32_t col_no)
{
    struct ast_array_access *ast = weak_calloc(1, sizeof (struct ast_array_access));
    ast->name = name;
    ast->indices = indices;
    return ast_node_init(AST_ARRAY_ACCESS, ast, line_no, col_no);
}

void ast_array_access_cleanup(struct ast_array_access *ast)
{
    ast_node_cleanup(ast->indices);
    weak_free(ast->name);
    weak_free(ast);
}


/**********************************************
 **              Array declaration           **
 **********************************************/
struct ast_node *ast_array_decl_init(
    enum data_type   dt,
    char            *name,
    char            *type_name,
    struct ast_node *arity,
    uint16_t         ptr_depth,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_array_decl *ast = weak_calloc(1, sizeof (struct ast_array_decl));
    ast->dt = dt;
    ast->name = name;
    ast->type_name = type_name;
    ast->arity = arity;
    ast->ptr_depth = ptr_depth;
    ast->body = body;
    return ast_node_init(AST_ARRAY_DECL, ast, line_no, col_no);
}

void ast_array_decl_cleanup(struct ast_array_decl *ast)
{
    ast_node_cleanup(ast->arity);
    ast_node_cleanup(ast->body);
    if (ast->type_name)
        weak_free(ast->type_name);
    weak_free(ast->name);
    weak_free(ast);
}


/**********************************************
 **              Binary expression           **
 **********************************************/
struct ast_node *ast_binary_init(
    enum token_type  op,
    struct ast_node *lhs,
    struct ast_node *rhs,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_binary *ast = weak_calloc(1, sizeof (struct ast_binary));
    ast->op = op;
    ast->lhs = lhs;
    ast->rhs = rhs;
    return ast_node_init(AST_BINARY, ast, line_no, col_no);
}

void ast_binary_cleanup(struct ast_binary *ast)
{
    ast_node_cleanup(ast->lhs);
    ast_node_cleanup(ast->rhs);
    weak_free(ast);
}


/**********************************************
 **              Boolean                     **
 **********************************************/
struct ast_node *ast_bool_init(bool value, uint32_t line_no, uint32_t col_no)
{
    struct ast_bool *ast = weak_calloc(1, sizeof (struct ast_bool));
    ast->value = value;
    return ast_node_init(AST_BOOL, ast, line_no, col_no);
}

void ast_bool_cleanup(struct ast_bool *ast)
{
    weak_free(ast);
}


/**********************************************
 **              Break statement             **
 **********************************************/
struct ast_node *ast_break_init(uint32_t line_no, uint32_t col_no)
{
    struct ast_break *ast = weak_calloc(1, sizeof (struct ast_break));
    return ast_node_init(AST_BREAK_STMT, ast, line_no, col_no);
}

void ast_break_cleanup(struct ast_break *ast)
{
    weak_free(ast);
}


/**********************************************
 **         Goto statement and label         **
 **********************************************/
struct ast_node *ast_goto_init(char *label, uint32_t line_no, uint32_t col_no)
{
    struct ast_goto *ast = weak_calloc(1, sizeof (struct ast_goto));
    ast->label = label;
    return ast_node_init(AST_GOTO_STMT, ast, line_no, col_no);
}

void ast_goto_cleanup(struct ast_goto *ast)
{
    weak_free(ast->label);
    weak_free(ast);
}

struct ast_node *ast_label_init(char *label, uint32_t line_no, uint32_t col_no)
{
    struct ast_label *ast = weak_calloc(1, sizeof (struct ast_label));
    ast->label = label;
    return ast_node_init(AST_LABEL_STMT, ast, line_no, col_no);
}

void ast_label_cleanup(struct ast_label *ast)
{
    weak_free(ast->label);
    weak_free(ast);
}


/**********************************************
 **              Case label                  **
 **********************************************/
struct ast_node *ast_case_init(
    struct ast_node *value,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_case *ast = weak_calloc(1, sizeof (struct ast_case));
    ast->value = value;
    ast->body = body;
    return ast_node_init(AST_CASE_STMT, ast, line_no, col_no);
}

void ast_case_cleanup(struct ast_case *ast)
{
    ast_node_cleanup(ast->value);
    ast_node_cleanup(ast->body);
    weak_free(ast);
}


/**********************************************
 **              Character                   **
 **********************************************/
struct ast_node *ast_char_init(char value, uint32_t line_no, uint32_t col_no)
{
    struct ast_char *ast = weak_calloc(1, sizeof (struct ast_char));
    ast->value = value;
    return ast_node_init(AST_CHAR, ast, line_no, col_no);
}

void ast_char_cleanup(struct ast_char *ast)
{
    weak_free(ast);
}


/**********************************************
 **              Compound statement          **
 **********************************************/
struct ast_node *ast_compound_init(
    uint64_t          size,
    struct ast_node **stmts,
    uint32_t          line_no,
    uint32_t          col_no
) {
    struct ast_compound *ast = weak_calloc(1, sizeof (struct ast_compound));
    ast->size = size;
    ast->stmts = stmts;
    return ast_node_init(AST_COMPOUND_STMT, ast, line_no, col_no);
}

void ast_compound_cleanup(struct ast_compound *ast)
{
    for (uint64_t i = 0; i < ast->size; ++i)
        ast_node_cleanup(ast->stmts[i]);

    weak_free(ast->stmts);
    weak_free(ast);
}


/**********************************************
 **           Conditional operator           **
 **********************************************/
struct ast_node *ast_conditional_init(
    struct ast_node *cond,
    struct ast_node *lhs,
    struct ast_node *rhs,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_conditional *ast = weak_calloc(1, sizeof (struct ast_conditional));
    ast->cond = cond;
    ast->lhs = lhs;
    ast->rhs = rhs;
    return ast_node_init(AST_CONDITIONAL, ast, line_no, col_no);
}

void ast_conditional_cleanup(struct ast_conditional *ast)
{
    ast_node_cleanup(ast->cond);
    ast_node_cleanup(ast->lhs);
    ast_node_cleanup(ast->rhs);
    weak_free(ast);
}


/**********************************************
 **              Continue statement          **
 **********************************************/
struct ast_node *ast_continue_init(uint32_t line_no, uint32_t col_no)
{
    struct ast_continue *ast = weak_calloc(1, sizeof (struct ast_continue));
    return ast_node_init(AST_CONTINUE_STMT, ast, line_no, col_no);
}

void ast_continue_cleanup(struct ast_continue *ast)
{
    weak_free(ast);
}


/**********************************************
 **              Do while                    **
 **********************************************/
struct ast_node *ast_do_while_init(
    struct ast_node *body,
    struct ast_node *cond,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_do_while *ast = weak_calloc(1, sizeof (struct ast_do_while));
    ast->body = body;
    ast->cond = cond;
    return ast_node_init(AST_DO_WHILE_STMT, ast, line_no, col_no);
}

void ast_do_while_cleanup(struct ast_do_while *ast)
{
    ast_node_cleanup(ast->body);
    ast_node_cleanup(ast->cond);
    weak_free(ast);
}


/**********************************************
 **          Floating point literal          **
 **********************************************/
struct ast_node *ast_float_init(double value, uint32_t line_no, uint32_t col_no)
{
    struct ast_float *ast = weak_calloc(1, sizeof (struct ast_float));
    ast->value = value;
    return ast_node_init(AST_FLOAT, ast, line_no, col_no);
}

void ast_float_cleanup(struct ast_float *ast)
{
    weak_free(ast);
}


/**********************************************
 **              For statement               **
 **********************************************/
struct ast_node *ast_for_init(
    struct ast_node *init,
    struct ast_node *cond,
    struct ast_node *increment,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_for *ast = weak_calloc(1, sizeof (struct ast_for));
    ast->init = init;
    ast->cond = cond;
    ast->increment = increment;
    ast->body = body;
    return ast_node_init(AST_FOR_STMT, ast, line_no, col_no);
}

void ast_for_cleanup(struct ast_for *ast)
{
    ast_node_cleanup(ast->init);
    ast_node_cleanup(ast->cond);
    ast_node_cleanup(ast->increment);
    ast_node_cleanup(ast->body);
    weak_free(ast);
}


/**********************************************
 **           Range for statement            **
 **********************************************/
struct ast_node *ast_for_range_init(
    struct ast_node *iter,
    struct ast_node *range_target,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_for_range *ast = weak_calloc(1, sizeof (struct ast_for_range));
    ast->iter = iter;
    ast->range_target = range_target;
    ast->body = body;
    return ast_node_init(AST_FOR_RANGE_STMT, ast, line_no, col_no);
}

void ast_for_range_cleanup(struct ast_for_range *ast)
{
    ast_node_cleanup(ast->iter);
    ast_node_cleanup(ast->range_target);
    ast_node_cleanup(ast->body);
    weak_free(ast);
}


/**********************************************
 **              Function call               **
 **********************************************/
struct ast_node *ast_fn_call_init(
    char            *name,
    struct ast_node *args,
    uint32_t         line_no,
    uint32_t         col_no
) {
    if (args->type != AST_COMPOUND_STMT)
        weak_fatal_error("Expected compound statement as function call arguments list.");

    struct ast_fn_call *ast = weak_calloc(1, sizeof (struct ast_fn_call));
    ast->name = name;
    ast->args = args;
    return ast_node_init(AST_FUNCTION_CALL, ast, line_no, col_no);
}

void ast_fn_call_cleanup(struct ast_fn_call *ast)
{
    if (ast->callee)
        ast_node_cleanup(ast->callee);
    ast_node_cleanup(ast->args);
    weak_free(ast->name);
    weak_free(ast);
}


/**********************************************
 **              Function declaration        **
 **********************************************/
struct ast_node *ast_fn_decl_init(
    enum data_type   data_type,
    uint16_t         ptr_depth,
    char            *name,
    struct ast_node *args,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_fn_decl *ast = weak_calloc(1, sizeof (struct ast_fn_decl));
    ast->data_type = data_type;
    ast->ptr_depth = ptr_depth;
    ast->name = name;
    ast->args = args;
    ast->body = body;
    return ast_node_init(AST_FUNCTION_DECL, ast, line_no, col_no);
}

void ast_fn_decl_cleanup(struct ast_fn_decl *ast)
{
    ast_node_cleanup(ast->args);
    ast_node_cleanup(ast->body);
    weak_free(ast->name);
    weak_free(ast);
}


/**********************************************
 **              If statement                **
 **********************************************/
struct ast_node *ast_if_init(
    struct ast_node *cond,
    struct ast_node *body,
    struct ast_node *else_body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_if *ast = weak_calloc(1, sizeof (struct ast_if));
    ast->cond = cond;
    ast->body = body;
    ast->else_body = else_body;
    return ast_node_init(AST_IF_STMT, ast, line_no, col_no);
}

void ast_if_cleanup(struct ast_if *ast)
{
    ast_node_cleanup(ast->cond);
    ast_node_cleanup(ast->body);
    ast_node_cleanup(ast->else_body);

    weak_free(ast);
}


/**********************************************
 **              Structure access            **
 **********************************************/
struct ast_node *ast_member_init(
    struct ast_node *structure,
    struct ast_node *member,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_member *ast = weak_calloc(1, sizeof (struct ast_member));
    ast->structure = structure;
    ast->member = member;
    return ast_node_init(AST_MEMBER, ast, line_no, col_no);
}

void ast_member_cleanup(struct ast_member *ast)
{
    ast_node_cleanup(ast->member);
    ast_node_cleanup(ast->structure);
    weak_free(ast);
}

/**********************************************
 **              Integral literal            **
 **********************************************/
struct ast_node *ast_int_init(int64_t value, uint32_t line_no, uint32_t col_no)
{
    struct ast_int *ast = weak_calloc(1, sizeof (struct ast_int));
    ast->value = value;
    return ast_node_init(AST_INT, ast, line_no, col_no);
}

void ast_int_cleanup(struct ast_int *ast)
{
    weak_free(ast);
}


/**********************************************
 **              Return statement            **
 **********************************************/
struct ast_node *ast_ret_init(struct ast_node *op, uint32_t line_no, uint32_t col_no)
{
    struct ast_ret *ast = weak_calloc(1, sizeof (struct ast_ret));
    ast->op = op;
    return ast_node_init(AST_RETURN_STMT, ast, line_no, col_no);
}

void ast_ret_cleanup(struct ast_ret *ast)
{
    ast_node_cleanup(ast->op);

    weak_free(ast);
}


/**********************************************
 **              String literal              **
 **********************************************/
struct ast_node *ast_string_init(
    uint64_t  len,
    char     *value,
    uint32_t  line_no,
    uint32_t  col_no
) {
    struct ast_string *ast = weak_calloc(1, sizeof (struct ast_string));
    ast->len = len;
    ast->value = value;
    return ast_node_init(AST_STRING, ast, line_no, col_no);
}

void ast_string_cleanup(struct ast_string *ast)
{
    weak_free(ast->value);
    weak_free(ast);
}


/**********************************************
 **          Structure declaration           **
 **********************************************/
struct ast_node *ast_struct_decl_init(char *name, struct ast_node *decls, uint32_t line_no, uint32_t col_no)
{
    struct ast_struct_decl *ast = weak_calloc(1, sizeof (struct ast_struct_decl));
    ast->name = name;
    ast->decls = decls;
    return ast_node_init(AST_STRUCT_DECL, ast, line_no, col_no);
}

void ast_struct_decl_cleanup(struct ast_struct_decl *ast)
{
    ast_node_cleanup(ast->decls);
    weak_free(ast->name);
    weak_free(ast);
}


/**********************************************
 **              Switch statement            **
 **********************************************/
struct ast_node *ast_switch_init(
    struct ast_node *cond,
    struct ast_node *cases,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_switch *ast = weak_calloc(1, sizeof (struct ast_switch));
    ast->cond = cond;
    ast->cases = cases;
    return ast_node_init(AST_SWITCH_STMT, ast, line_no, col_no);
}

void ast_switch_cleanup(struct ast_switch *ast)
{
    ast_node_cleanup(ast->cond);
    ast_node_cleanup(ast->cases);
    weak_free(ast);
}


/**********************************************
 **              Symbol                      **
 **********************************************/
struct ast_node *ast_sym_init(char *value, uint32_t line_no, uint32_t col_no)
{
    struct ast_sym *ast = weak_calloc(1, sizeof (struct ast_sym));
    ast->value = value;
    return ast_node_init(AST_SYMBOL, ast, line_no, col_no);
}

void ast_sym_cleanup(struct ast_sym *ast)
{
    weak_free(ast->value);
    weak_free(ast);
}


/**********************************************
 **              Unary statement             **
 **********************************************/
struct ast_node *ast_unary_init(
    enum ast_type    type,
    enum token_type  op,
    struct ast_node *operand,
    uint32_t         line_no,
    uint32_t         col_no
) {
    if (type != AST_PREFIX_UNARY && type != AST_POSTFIX_UNARY) {
        weak_fatal_error("Expected prefix or postfix unary type.");
    }

    struct ast_unary *ast = weak_calloc(1, sizeof (struct ast_unary));
    ast->step = 1;
    ast->op = op;
    ast->operand = operand;
    return ast_node_init(type, ast, line_no, col_no);
}

void ast_unary_cleanup(struct ast_unary *ast)
{
    ast_node_cleanup(ast->operand);
    weak_free(ast);
}


/**********************************************
 **              Variable declaration        **
 **********************************************/
struct ast_node *ast_var_decl_init(
    enum data_type   dt,
    char            *name,
    char            *type_name,
    uint16_t         ptr_depth,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_var_decl *ast = weak_calloc(1, sizeof (struct ast_var_decl));
    ast->dt = dt;
    ast->name = name;
    ast->type_name = type_name;
    ast->body = body;
    ast->ptr_depth = ptr_depth;
    return ast_node_init(AST_VAR_DECL, ast, line_no, col_no);
}

void ast_var_decl_cleanup(struct ast_var_decl *ast)
{
    weak_free(ast->name);

    if (ast->type_name)
        weak_free(ast->type_name);

    ast_node_cleanup(ast->body);
    weak_free(ast);
}


/**********************************************
 **              While statement             **
 **********************************************/
struct ast_node *ast_while_init(
    struct ast_node *cond,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_while *ast = weak_calloc(1, sizeof (struct ast_while));
    ast->cond = cond;
    ast->body = body;
    return ast_node_init(AST_WHILE_STMT, ast, line_no, col_no);
}

void ast_while_cleanup(struct ast_while *ast)
{
    ast_node_cleanup(ast->cond);
    ast_node_cleanup(ast->body);
    weak_free(ast);
}


/**********************************************
 **              AST Node                    **
 **********************************************/
struct ast_node *ast_node_init(enum ast_type type, void *ast, uint32_t line_no, uint32_t col_no)
{
    struct ast_node *node = weak_calloc(1, sizeof (struct ast_node));
    node->type = type;
    node->ast = ast;
    node->line_no = line_no;
    node->col_no = col_no;
    node->file = weak_source_filename();
    return node;
}


/**********************************************
 **              Implicit cast               **
 **********************************************/
wur struct ast_node *ast_implicit_cast_init(
    enum data_type   to,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_implicit_cast *ast = weak_calloc(1, sizeof (struct ast_implicit_cast));
    ast->to = to;
    ast->body = body;
    return ast_node_init(AST_IMPLICIT_CAST, ast, line_no, col_no);
}

void ast_implicit_cast_cleanup(struct ast_implicit_cast *ast)
{
    if (ast->type_name)
        weak_free(ast->type_name);
    ast_node_cleanup(ast->body);
    weak_free(ast);
}


void ast_node_cleanup(struct ast_node *ast)
{
    if (!ast) return;
    if (ast->sym_attr) {
        weak_free(ast->sym_attr);
    }
    switch (ast->type) {
    case AST_CHAR:
        ast_char_cleanup(ast->ast);
        break;
    case AST_INT:
        ast_int_cleanup(ast->ast);
        break;
    case AST_FLOAT:
        ast_float_cleanup(ast->ast);
        break;
    case AST_STRING:
        ast_string_cleanup(ast->ast);
        break;
    case AST_BOOL:
        ast_bool_cleanup(ast->ast);
        break;
    case AST_SYMBOL:
        ast_sym_cleanup(ast->ast);
        break;
    case AST_VAR_DECL:
        ast_var_decl_cleanup(ast->ast);
        break;
    case AST_ARRAY_DECL:
        ast_array_decl_cleanup(ast->ast);
        break;
    case AST_STRUCT_DECL:
        ast_struct_decl_cleanup(ast->ast);
        break;
    case AST_BREAK_STMT:
        ast_break_cleanup(ast->ast);
        break;
    case AST_GOTO_STMT:
        ast_goto_cleanup(ast->ast);
        break;
    case AST_LABEL_STMT:
        ast_label_cleanup(ast->ast);
        break;
    case AST_CONTINUE_STMT:
        ast_continue_cleanup(ast->ast);
        break;
    case AST_BINARY:
        ast_binary_cleanup(ast->ast);
        break;
    case AST_PREFIX_UNARY:
    case AST_POSTFIX_UNARY: /* Fall through. */
        ast_unary_cleanup(ast->ast);
        break;
    case AST_ARRAY_ACCESS:
        ast_array_access_cleanup(ast->ast);
        break;
    case AST_MEMBER:
        ast_member_cleanup(ast->ast);
        break;
    case AST_CONDITIONAL:
        ast_conditional_cleanup(ast->ast);
        break;
    case AST_IF_STMT:
        ast_if_cleanup(ast->ast);
        break;
    case AST_SWITCH_STMT:
        ast_switch_cleanup(ast->ast);
        break;
    case AST_CASE_STMT:
        ast_case_cleanup(ast->ast);
        break;
    case AST_FOR_STMT:
        ast_for_cleanup(ast->ast);
        break;
    case AST_FOR_RANGE_STMT:
        ast_for_range_cleanup(ast->ast);
        break;
    case AST_WHILE_STMT:
        ast_while_cleanup(ast->ast);
        break;
    case AST_DO_WHILE_STMT:
        ast_do_while_cleanup(ast->ast);
        break;
    case AST_RETURN_STMT:
        ast_ret_cleanup(ast->ast);
        break;
    case AST_COMPOUND_STMT:
        ast_compound_cleanup(ast->ast);
        break;
    case AST_FUNCTION_DECL:
        ast_fn_decl_cleanup(ast->ast);
        break;
    case AST_FUNCTION_CALL:
        ast_fn_call_cleanup(ast->ast);
        break;
    case AST_IMPLICIT_CAST:
        ast_implicit_cast_cleanup(ast->ast);
        break;
    default: {
        enum ast_type t = ast->type;
        weak_unreachable("Unknown AST type (%d, %s).", t, ast_type_to_string(t));
    }
    }
    weak_free(ast);
}


static bool is_assignment_op(enum token_type op)
{
    switch (op) {
    case TOK_ASSIGN:
    case TOK_MUL_ASSIGN:
    case TOK_DIV_ASSIGN:
    case TOK_MOD_ASSIGN:
    case TOK_PLUS_ASSIGN:
    case TOK_MINUS_ASSIGN:
    case TOK_SHL_ASSIGN:
    case TOK_SHR_ASSIGN:
    case TOK_BIT_AND_ASSIGN:
    case TOK_BIT_OR_ASSIGN:
    case TOK_XOR_ASSIGN:
        return 1;
    default:
        return 0;
    }
}

/* `*out` is copy of `ast`, or NULL, if there is no operand.

   \return Whether expression can be copied. */
static bool clone_operand(const struct ast_node *ast, struct ast_node **out)
{
    *out = ast ? ast_node_clone(ast) : NULL;
    return !ast || *out;
}

static char *clone_name(const char *name)
{
    return name ? strdup(name) : NULL;
}

struct ast_node *ast_node_clone(const struct ast_node *ast)
{
    struct ast_node *copy = NULL;
    struct ast_node *a    = NULL;
    struct ast_node *b    = NULL;
    struct ast_node *c    = NULL;
    uint32_t         line = ast->line_no;
    uint32_t         col  = ast->col_no;

    switch (ast->type) {
    case AST_CHAR:
        copy = ast_char_init(((struct ast_char *) ast->ast)->value, line, col);
        break;
    case AST_INT:
        copy = ast_int_init(((struct ast_int *) ast->ast)->value, line, col);
        break;
    case AST_FLOAT:
        copy = ast_float_init(((struct ast_float *) ast->ast)->value, line, col);
        break;
    case AST_BOOL:
        copy = ast_bool_init(((struct ast_bool *) ast->ast)->value, line, col);
        break;
    case AST_SYMBOL:
        copy = ast_sym_init(strdup(((struct ast_sym *) ast->ast)->value), line, col);
        break;
    case AST_STRING: {
        /* May contain '\0'. */
        struct ast_string *str   = ast->ast;
        char              *value = weak_calloc(str->len + 1, 1);
        memcpy(value, str->value, str->len);
        copy = ast_string_init(str->len, value, line, col);
        break;
    }
    case AST_BINARY: {
        struct ast_binary *bin = ast->ast;
        if (is_assignment_op(bin->op)) {
            return NULL;
        }
        if (clone_operand(bin->lhs, &a) && clone_operand(bin->rhs, &b)) {
            copy = ast_binary_init(bin->op, a, b, line, col);
        }
        break;
    }
    case AST_PREFIX_UNARY: {
        struct ast_unary *unary = ast->ast;
        if (unary->op == TOK_INC || unary->op == TOK_DEC) {
            return NULL;
        }
        if (clone_operand(unary->operand, &a)) {
            copy = ast_unary_init(ast->type, unary->op, a, line, col);
            ((struct ast_unary *) copy->ast)->step = unary->step;
        }
        break;
    }
    case AST_ARRAY_ACCESS: {
        struct ast_array_access *access = ast->ast;
        if (clone_operand(access->indices, &a)) {
            copy = ast_array_access_init(strdup(access->name), a, line, col);
        }
        break;
    }
    case AST_MEMBER: {
        struct ast_member *member = ast->ast;
        if (clone_operand(member->structure, &a) && clone_operand(member->member, &b)) {
            copy = ast_member_init(a, b, line, col);
        }
        break;
    }
    case AST_CONDITIONAL: {
        struct ast_conditional *cond = ast->ast;
        if (clone_operand(cond->cond, &a) && clone_operand(cond->lhs, &b) && clone_operand(cond->rhs, &c)) {
            copy = ast_conditional_init(a, b, c, line, col);
        }
        break;
    }
    case AST_IMPLICIT_CAST: {
        struct ast_implicit_cast *cast = ast->ast;
        if (clone_operand(cast->body, &a)) {
            copy = ast_implicit_cast_init(cast->to, a, line, col);
            struct ast_implicit_cast *to = copy->ast;
            to->ptr_depth = cast->ptr_depth;
            to->type_name = clone_name(cast->type_name);
        }
        break;
    }
    case AST_COMPOUND_STMT: {
        /* Indices of array or comma operator. */
        struct ast_compound *list  = ast->ast;
        struct ast_node    **stmts = weak_calloc(list->size ? list->size : 1, sizeof (struct ast_node *));
        for (uint64_t i = 0; i < list->size; ++i) {
            if (!clone_operand(list->stmts[i], &stmts[i])) {
                while (i > 0) {
                    ast_node_cleanup(stmts[--i]);
                }
                weak_free(stmts);
                return NULL;
            }
        }
        copy = ast_compound_init(list->size, stmts, line, col);
        ((struct ast_compound *) copy->ast)->is_comma = list->is_comma;
        break;
    }
    default:
        return NULL;
    }

    if (!copy) {
        ast_node_cleanup(a);
        ast_node_cleanup(b);
        ast_node_cleanup(c);
        return NULL;
    }

    copy->attr_unused = ast->attr_unused;
    copy->void_cast   = ast->void_cast;
    copy->file        = ast->file;
    return copy;
}
