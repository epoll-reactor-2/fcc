/* type_anal.c - Type checker.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/anal/anal.h"
#include "front_end/anal/ast_storage.h"
#include "front_end/ast/ast.h"
#include "front_end/ast/ast_dump.h"
#include "front_end/lex/data_type.h"
#include "util/diagnostic.h"
#include "util/lexical.h"
#include "util/unreachable.h"
#include <assert.h>

static enum data_type     last_dt = D_T_UNKNOWN;
static uint16_t           last_indir_lvl = 0;
static enum data_type     last_return_dt = D_T_UNKNOWN;
static struct ast_storage storage;

static void init()
{
    ast_storage_init(&storage);
}

static void reset()
{
    last_dt = D_T_UNKNOWN;
    last_return_dt = D_T_UNKNOWN;
    ast_storage_free(&storage);
}

static void visit(struct ast_node *ast);

static void visit_char  () { last_indir_lvl = 0; last_dt = D_T_CHAR; }
static void visit_num   () { last_indir_lvl = 0; last_dt = D_T_INT; }
static void visit_float () { last_indir_lvl = 0; last_dt = D_T_DOUBLE; }
static void visit_string() { last_indir_lvl = 0; last_dt = D_T_STRING; }
static void visit_bool  () { last_indir_lvl = 0; last_dt = D_T_BOOL; }

static bool is_null_pointer_constant(struct ast_node *ast)
{
    while (ast->type == AST_IMPLICIT_CAST)
        ast = ((struct ast_implicit_cast *) ast->ast)->body;

    return ast->type == AST_INT && ((struct ast_int *) ast->ast)->value == 0;
}

/* String literal is array of `char`, which is converted
   to `char *`, when used as value. */
static void string_as_char_ptr(enum data_type *dt, uint64_t *indir)
{
    if (*dt == D_T_STRING) {
        *dt = D_T_CHAR;
        *indir = 1;
    }
}

static void visit_implicit_cast(struct ast_node *ast)
{
    struct ast_implicit_cast *cast = ast->ast;

    visit(cast->body);
    last_dt = cast->to;
    last_indir_lvl = cast->ptr_depth;
}

static bool correct_bin_ops(enum token_type op, enum data_type t)
{
    bool are_correct = false;

    switch (op) {
    case TOK_ASSIGN: /* Fall through. */
        /* We need only check if there are same types on assignment. */
        are_correct = true;
        break;
    /* Integer and floats. */
    case TOK_LE:
    case TOK_LT:
    case TOK_GE:
    case TOK_GT:
    case TOK_EQ:
    case TOK_NEQ:
    case TOK_OR:
    case TOK_AND: /* Fall through. */
        switch (t) {
        case D_T_BOOL:
        case D_T_CHAR:
        case D_T_FLOAT:
        case D_T_DOUBLE: /* Fall through. */
            last_dt = D_T_INT;
            break;
        default:
            if (data_type_is_extended(t))
                last_dt = D_T_INT;
            break;
        }
        /* Fall through. */
    case TOK_PLUS:
    case TOK_MINUS:
    case TOK_STAR:
    case TOK_SLASH:
    case TOK_MUL_ASSIGN:
    case TOK_DIV_ASSIGN:
    case TOK_PLUS_ASSIGN:
    case TOK_MINUS_ASSIGN: /* Fall through. */
        are_correct |= data_type_is_integral(t);
        are_correct |= t == D_T_BOOL;
        are_correct |= data_type_is_float(t);
        break;
    /* Only integers. */
    case TOK_BIT_OR:
    case TOK_BIT_AND:
    case TOK_XOR:
    case TOK_SHL:
    case TOK_SHR:
    case TOK_MOD:
    case TOK_MOD_ASSIGN:
    case TOK_BIT_OR_ASSIGN:
    case TOK_BIT_AND_ASSIGN:
    case TOK_XOR_ASSIGN:
    case TOK_SHL_ASSIGN:
    case TOK_SHR_ASSIGN: /* Fall through. */
        are_correct |= data_type_is_integral(t);
        are_correct |= t == D_T_BOOL;
        break;
    default:
        break;
    }

    return are_correct;
}

/* Pointers are compatible, when they have the same type, or
   one of them is `void *` (C11, 6.3.2.3). */
static bool pointers_compatible(
    enum data_type l_dt, uint64_t l_indir_lvl,
    enum data_type r_dt, uint64_t r_indir_lvl
) {
    if (l_indir_lvl == 1 && l_dt == D_T_VOID)
        return r_indir_lvl > 0;
    if (r_indir_lvl == 1 && r_dt == D_T_VOID)
        return l_indir_lvl > 0;
    if (l_indir_lvl != r_indir_lvl)
        return 0;
    /* Pointers to integers, which differ only in signedness, are
       accepted by GCC (-Wpointer-sign). */
    return l_dt == r_dt || (
        data_type_is_integral(l_dt) && data_type_is_integral(r_dt) &&
        data_type_size[l_dt] == data_type_size[r_dt]
    );
}

static void visit_binary_pointer(
    struct ast_node *ast,
    enum data_type l_dt, uint64_t l_indir_lvl,
    enum data_type r_dt, uint64_t r_indir_lvl,
    bool are_same
) {
    struct ast_binary *stmt = ast->ast;
    enum token_type    op   = stmt->op;
    bool is_add = op == TOK_PLUS || op == TOK_PLUS_ASSIGN;
    bool is_sub = op == TOK_MINUS || op == TOK_MINUS_ASSIGN;
    bool is_cmp = op == TOK_LT || op == TOK_GT || op == TOK_LE || op == TOK_GE ||
                  op == TOK_EQ || op == TOK_NEQ || op == TOK_AND || op == TOK_OR;

    /* Pointer and integer (C11, 6.5.6). */
    if ((is_add || is_sub) && r_indir_lvl == 0 && data_type_is_integral(r_dt)) {
        last_dt = l_dt;
        last_indir_lvl = l_indir_lvl;
        return;
    }
    if (op == TOK_PLUS && l_indir_lvl == 0 && data_type_is_integral(l_dt)) {
        last_dt = r_dt;
        last_indir_lvl = r_indir_lvl;
        return;
    }
    /* Difference of pointers. */
    if (op == TOK_MINUS && l_indir_lvl > 0 && r_indir_lvl > 0) {
        last_dt = D_T_LONG;
        last_indir_lvl = 0;
        return;
    }
    /* Pointer as condition. */
    if ((op == TOK_AND || op == TOK_OR) && (l_indir_lvl == 0 || r_indir_lvl == 0)) {
        last_dt = D_T_INT;
        last_indir_lvl = 0;
        return;
    }

    bool correct_ops = l_indir_lvl == r_indir_lvl;
    bool compatible  = pointers_compatible(l_dt, l_indir_lvl, r_dt, r_indir_lvl);

    if ((!are_same || !correct_ops) && !compatible)
        weak_compile_error(
            ast->line_no,
            ast->col_no,
            "Indirection level mismatch (%d vs %d)",
            l_indir_lvl,
            r_indir_lvl
        );

    if (is_cmp) {
        last_dt = D_T_INT;
        last_indir_lvl = 0;
    } else {
        last_dt = l_dt;
        last_indir_lvl = l_indir_lvl;
    }
}

static void visit_binary(struct ast_node *ast)
{
    struct ast_binary *stmt = ast->ast;

    visit(stmt->lhs);
    enum data_type l_dt = last_dt;
    uint64_t l_indir_lvl = last_indir_lvl;

    visit(stmt->rhs);
    enum data_type r_dt = last_dt;
    uint64_t r_indir_lvl = last_indir_lvl;

    string_as_char_ptr(&l_dt, &l_indir_lvl);
    string_as_char_ptr(&r_dt, &r_indir_lvl);

    /* Integer constant 0 is null pointer (C11, 6.3.2.3), but not
       in `p + 0` and `p - 0`. */
    bool offset = stmt->op == TOK_PLUS || stmt->op == TOK_MINUS ||
                  stmt->op == TOK_PLUS_ASSIGN || stmt->op == TOK_MINUS_ASSIGN;
    if (!offset && l_indir_lvl > 0 && r_indir_lvl == 0 && is_null_pointer_constant(stmt->rhs)) {
        r_dt = l_dt;
        r_indir_lvl = l_indir_lvl;
    }
    if (!offset && r_indir_lvl > 0 && l_indir_lvl == 0 && is_null_pointer_constant(stmt->lhs)) {
        l_dt = r_dt;
        l_indir_lvl = r_indir_lvl;
    }

    /* Operands of logical operators are compared with 0,
       result is int (C11, 6.5.13, 6.5.14). */
    if (stmt->op == TOK_AND || stmt->op == TOK_OR) {
        bool l_scalar = l_indir_lvl > 0 || l_dt == D_T_BOOL || data_type_is_integral(l_dt);
        bool r_scalar = r_indir_lvl > 0 || r_dt == D_T_BOOL || data_type_is_integral(r_dt);
        if (l_scalar && r_scalar) {
            last_dt = D_T_INT;
            last_indir_lvl = 0;
            return;
        }
    }

    /* Value converted to `bool` is made 0 or 1 by parser. */
    if ((stmt->op == TOK_ASSIGN || stmt->op == TOK_BIT_OR_ASSIGN ||
         stmt->op == TOK_BIT_AND_ASSIGN || stmt->op == TOK_XOR_ASSIGN) &&
        l_dt == D_T_BOOL && l_indir_lvl == 0 &&
        r_indir_lvl == 0 && data_type_is_integral(r_dt)) {
        last_dt = D_T_BOOL;
        return;
    }

    bool are_same = false;
    are_same |= l_dt == D_T_BOOL  && r_dt == D_T_BOOL;
    are_same |= l_dt == D_T_CHAR  && r_dt == D_T_CHAR;
    are_same |= l_dt == D_T_FLOAT && r_dt == D_T_FLOAT;
    are_same |= l_dt == D_T_DOUBLE && r_dt == D_T_DOUBLE;
    are_same |= l_dt == D_T_INT   && r_dt == D_T_INT;
    are_same |= l_dt == r_dt && data_type_is_extended(l_dt);

    if (l_indir_lvl == 0 && r_indir_lvl == 0) {
        bool correct_ops = correct_bin_ops(stmt->op, l_dt);
        if (!are_same || !correct_ops)
            weak_compile_error(
                ast->line_no,
                ast->col_no,
                "Cannot apply `%s` to %s and %s",
                tok_to_string(stmt->op),
                data_type_to_string(l_dt),
                data_type_to_string(r_dt)
            );
    } else {
        visit_binary_pointer(ast, l_dt, l_indir_lvl, r_dt, r_indir_lvl, are_same);
    }
}

/* Operand of `&`: &a[N] is address of one past the last element. */
static struct ast_node *addr_operand;

static void visit_unary(struct ast_node *ast)
{
    struct ast_unary *stmt = ast->ast;
    if (stmt->op == TOK_BIT_AND)
        addr_operand = stmt->operand;
    visit(stmt->operand);
    enum data_type dt = last_dt;

    switch (stmt->op) {
    case TOK_INC:
    case TOK_DEC: /* Fall through. */
        /* Pointer is moved by its element. */
        if (!data_type_is_integral(dt) && !data_type_is_float(dt) && last_indir_lvl == 0)
            weak_compile_error(
                ast->line_no,
                ast->col_no,
                "Cannot apply `%s` to %s",
                tok_to_string(stmt->op),
                data_type_to_string(dt)
            );
        break;
    case TOK_BIT_AND: /* Address operator `&`. */
        ++last_indir_lvl;
        break;
    case TOK_STAR: /* Dereference operator `*`. */
        if (last_indir_lvl == 0)
            weak_compile_error(
                ast->line_no,
                ast->col_no,
                "Attempt to dereference integral type"
            );
        --last_indir_lvl;
        break;
    case TOK_MINUS:
    case TOK_TILDE: /* Fall through. */
        if (last_indir_lvl > 0 || !(
            data_type_is_integral(dt) || dt == D_T_BOOL ||
            (data_type_is_float(dt) && stmt->op == TOK_MINUS)
        ))
            weak_compile_error(
                ast->line_no,
                ast->col_no,
                "Cannot apply `%s` to %s",
                tok_to_string(stmt->op),
                last_indir_lvl > 0 ? "pointer" : data_type_to_string(dt)
            );
        break;
    case TOK_NOT:
        last_dt = D_T_INT;
        last_indir_lvl = 0;
        break;
    default:
        weak_unreachable("Invalid unary operand.");
    }
}

static void visit_symbol(struct ast_node *ast)
{
    struct ast_sym *stmt = ast->ast;
    struct ast_storage_decl *record = ast_storage_lookup(&storage, stmt->value);

    /* Function designator is a pointer to function. */
    if (!record || record->data_type == D_T_FUNC) {
        last_dt = D_T_VOID;
        last_indir_lvl = 1;
        return;
    }

    last_dt = record->data_type;
    last_indir_lvl = record->ptr_depth;
}

static void visit_var_decl(struct ast_node *ast)
{
    struct ast_var_decl *decl = ast->ast;
    if (decl->body) {
        visit(decl->body);
        bool are_correct = 0;
        are_correct |= decl->dt == last_dt;
        are_correct |= decl->ptr_depth == 1 && last_dt == D_T_STRING;
        are_correct |= decl->ptr_depth > 0 && last_indir_lvl > 0 &&
                       pointers_compatible(decl->dt, decl->ptr_depth, last_dt, last_indir_lvl);
        are_correct |= decl->ptr_depth > 0 && is_null_pointer_constant(decl->body);
        /* Value converted to `bool` is made 0 or 1 by parser. */
        are_correct |= decl->dt == D_T_BOOL && decl->ptr_depth == 0 &&
                       last_indir_lvl == 0 && data_type_is_integral(last_dt);
        if (!are_correct)
            weak_compile_error(
                ast->line_no,
                ast->col_no,
                "Cannot assign %s to variable of type %s",
                data_type_to_string(last_dt),
                data_type_to_string(decl->dt)
            );
    }
    ast_storage_push_typed(&storage, decl->name, decl->dt, decl->ptr_depth, ast);
    last_dt = decl->dt;
    last_indir_lvl = decl->ptr_depth;
}

static void visit_array_decl(struct ast_node *ast)
{
    struct ast_array_decl *decl = ast->ast;
    /* Required to be compound. */
    struct ast_compound *dimensions = decl->arity->ast;
    /* Array is converted to pointer to its first element,
       when used as value (C11, 6.3.2.1). */
    ast_storage_push_typed(&storage, decl->name, decl->dt, decl->ptr_depth + dimensions->size, ast);
    last_dt = decl->dt;
    last_indir_lvl = decl->ptr_depth + dimensions->size;
}

#define MIN(a, b) ((a) < (b) ? (a) : (b))
static void out_of_range_analysis(struct ast_array_decl *decl, struct ast_node *indices_ast, bool is_addr)
{
    struct ast_compound *call_indices = indices_ast->ast;
    struct ast_compound *decl_indices = decl->arity->ast;
    assert(call_indices->size);
    assert(decl_indices->size);
    if (decl_indices->size < call_indices->size) {
        char index[16];
        ordinal_numeral(call_indices->size, index);
        weak_compile_error(
            call_indices->stmts[0]->line_no,
            call_indices->stmts[0]->col_no,
            "Cannot get %s index of %d dimensional array",
            index, decl_indices->size
        );
    }

    for (uint64_t i = 0; i < MIN(call_indices->size, decl_indices->size); ++i) {
        if (call_indices->stmts[i]->type != AST_INT)
            continue;
        struct ast_node *index_ast = call_indices->stmts[i];
        struct ast_int *num = index_ast->ast;
        struct ast_int *decl_index_ast = decl_indices->stmts[i]->ast;
        int32_t index = num->value;
        int32_t decl_index = decl_index_ast->value;

        if (index < 0)
            weak_compile_error(
                index_ast->line_no,
                index_ast->col_no,
                "Array index less than zero"
            );

        if (index >= decl_index && !(is_addr && index == decl_index) && !(i == 0 && decl->unsized))
            weak_compile_error(
                index_ast->line_no,
                index_ast->col_no,
                "Out of range! Index (which is %d) >= array size (which is %d)",
                index, decl_index
            );
    }
}
#undef MIN

static void visit_array_access(struct ast_node *ast)
{
    struct ast_array_access *stmt = ast->ast;
    struct ast_node *record = ast_storage_lookup(&storage, stmt->name)->ast;
    enum data_type decl_dt = D_T_UNKNOWN;

    if (record->type == AST_ARRAY_DECL) {
        struct ast_array_decl *decl = record->ast;
        out_of_range_analysis(decl, stmt->indices, ast == addr_operand);
        decl_dt = decl->dt;
    } else {
        /* If it is not an array, then obviously variable
           declaration. */
        struct ast_var_decl *decl = record->ast;
        if (decl->ptr_depth == 0)
            weak_compile_error(
                ast->line_no,
                ast->col_no,
                "Cannot get index of non-array type"
            );
        decl_dt = decl->dt;
    }
    struct ast_compound *enclosure = stmt->indices->ast;
    for (uint64_t i = 0; i < enclosure->size; ++i) {
        visit(enclosure->stmts[i]);
        if (!data_type_is_integral(last_dt))
            weak_compile_error(
                enclosure->stmts[i]->line_no,
                enclosure->stmts[i]->col_no,
                "Expected integer as array index, got %s",
                data_type_to_string(last_dt)
            );
    }

    /* Each subscript removes one level of indirection of array
       or pointer, element of `char *a[2]` is `char *`. */
    uint16_t depth = ast_storage_lookup(&storage, stmt->name)->ptr_depth;

    last_dt = decl_dt;
    last_indir_lvl = depth >= enclosure->size ? depth - enclosure->size : 0;
}

static void require_last_dt_convertible_to_bool(struct ast_node *location)
{
    enum data_type dt = last_dt;

    /* Pointer is compared with null pointer. */
    if (last_indir_lvl > 0)
        return;

    switch (dt) {
    case D_T_CHAR:
    case D_T_INT:
    case D_T_BOOL:
    case D_T_FLOAT:
    case D_T_DOUBLE:
    /* Address of literal: assert(!"message"). */
    case D_T_STRING:
        break;
    default:
        if (data_type_is_extended(dt))
            break;
        weak_compile_error(
            location->line_no,
            location->col_no,
            "Cannot convert %s to boolean",
            data_type_to_string(dt)
        );
    }
}

static void visit_if(struct ast_node *ast)
{
    struct ast_if *stmt = ast->ast;
    visit(stmt->cond);
    require_last_dt_convertible_to_bool(ast);

    visit(stmt->body);
    if (stmt->else_body)
        visit(stmt->else_body);
}

static void visit_for(struct ast_node *ast)
{
    struct ast_for *stmt = ast->ast;
    if (stmt->init)
        visit(stmt->init);
    if (stmt->cond) {
        visit(stmt->cond);
        require_last_dt_convertible_to_bool(ast);
    }
    if (stmt->increment)
        visit(stmt->increment);
    visit(stmt->body);
}

static void visit_conditional(struct ast_node *ast)
{
    struct ast_conditional *stmt = ast->ast;
    visit(stmt->cond);
    require_last_dt_convertible_to_bool(ast);

    visit(stmt->lhs);
    enum data_type l_dt = last_dt;
    uint64_t l_indir_lvl = last_indir_lvl;

    visit(stmt->rhs);
    enum data_type r_dt = last_dt;
    uint64_t r_indir_lvl = last_indir_lvl;

    string_as_char_ptr(&l_dt, &l_indir_lvl);
    string_as_char_ptr(&r_dt, &r_indir_lvl);

    bool are_compatible = l_dt == r_dt && l_indir_lvl == r_indir_lvl;
    /* Both operands have no value: `c ? (void) 0 : f()`. */
    are_compatible |= (l_dt == D_T_VOID && l_indir_lvl == 0) || (r_dt == D_T_VOID && r_indir_lvl == 0);
    are_compatible |= l_indir_lvl > 0 && r_indir_lvl > 0 &&
                      pointers_compatible(l_dt, l_indir_lvl, r_dt, r_indir_lvl);

    last_dt = l_dt;
    last_indir_lvl = l_indir_lvl;

    if (!are_compatible)
        weak_compile_error(
            ast->line_no,
            ast->col_no,
            "Operands of conditional operator have different types: %s%.*s and %s%.*s",
            data_type_to_string(l_dt),
            (int) l_indir_lvl, "****************",
            data_type_to_string(r_dt),
            (int) r_indir_lvl, "****************"
        );
}

static void visit_switch(struct ast_node *ast)
{
    struct ast_switch *stmt = ast->ast;
    visit(stmt->cond);
    if (last_indir_lvl > 0 || !data_type_is_integral(last_dt))
        weak_compile_error(
            ast->line_no,
            ast->col_no,
            "Switch condition must have integer type, got %s",
            last_indir_lvl > 0 ? "pointer" : data_type_to_string(last_dt)
        );
    visit(stmt->cases);
}

static void visit_case(struct ast_node *ast)
{
    struct ast_case *stmt = ast->ast;
    visit(stmt->body);
}

static void visit_while(struct ast_node *ast)
{
    struct ast_while *stmt = ast->ast;
    visit(stmt->cond);
    require_last_dt_convertible_to_bool(ast);
    visit(stmt->body);
}

static void visit_do_while(struct ast_node *ast)
{
    struct ast_do_while *stmt = ast->ast;
    visit(stmt->body);
    visit(stmt->cond);
    require_last_dt_convertible_to_bool(ast);
}

/* Last `return` gives integer constant 0, which is null pointer
   constant for function returning pointer (C11, 6.3.2.3). */
static bool last_return_null;

static void visit_return(struct ast_node *ast)
{
    struct ast_ret *stmt = ast->ast;
    if (stmt->op)
        visit(stmt->op);
    last_return_dt = last_dt;

    struct ast_node *op = stmt->op;
    while (op && op->type == AST_IMPLICIT_CAST)
        op = ((struct ast_implicit_cast *) op->ast)->body;
    last_return_null = op && op->type == AST_INT && ((struct ast_int *) op->ast)->value == 0;
}

static void visit_compound(struct ast_node *ast)
{
    struct ast_compound *stmt = ast->ast;
    ast_storage_start_scope(&storage);
    for (uint64_t i = 0; i < stmt->size; ++i)
        visit(stmt->stmts[i]);
    ast_storage_end_scope(&storage);
}

static char *decl_name(struct ast_node *decl)
{
    if (decl->type == AST_VAR_DECL)
        return ( (struct ast_var_decl *) decl->ast )->name;

    if (decl->type == AST_ARRAY_DECL)
        return ( (struct ast_array_decl *) decl->ast )->name;

    weak_unreachable("Declaration expected.");
}

static void visit_fn_call(struct ast_node *ast)
{
    struct ast_fn_call *call = ast->ast;

    /* Call through pointer: parameters are not known. */
    if (call->callee) {
        struct ast_compound *args = call->args->ast;
        visit(call->callee);
        for (uint64_t i = 0; i < args->size; ++i)
            visit(args->stmts[i]);
        last_dt = call->ret_dt;
        last_indir_lvl = call->ret_ptr_depth;
        return;
    }

    struct ast_node *decl = ast_storage_lookup(&storage, call->name)->ast;
    if (decl->type != AST_FUNCTION_DECL)
        weak_compile_error(
            ast->line_no,
            ast->col_no,
            "`%s` is not a function",
            call->name
        );

    struct ast_fn_decl *fun = decl->ast;
    struct ast_compound *fun_args = fun->args->ast;
    struct ast_compound *call_args = call->args->ast;
    assert(
        (fun_args->size == call_args->size || fun->variadic) &&
        "Call arguments size checked in function analyzer."
    );

    /* Variable arguments. */
    for (uint64_t i = fun_args->size; i < call_args->size; ++i)
        visit(call_args->stmts[i]);

    for (uint64_t i = 0; i < fun_args->size; ++i) {
        /* Type of parameter. It is not visited as declaration,
           since it would hide variable of the same name in
           current scope. */
        struct ast_node *param = fun_args->stmts[i];
        enum data_type l_dt = D_T_UNKNOWN;
        uint64_t l_indir_lvl = 0;
        if (param->type == AST_VAR_DECL) {
            l_dt = ((struct ast_var_decl *) param->ast)->dt;
            l_indir_lvl = ((struct ast_var_decl *) param->ast)->ptr_depth;
        } else {
            l_dt = ((struct ast_array_decl *) param->ast)->dt;
            l_indir_lvl = ((struct ast_array_decl *) param->ast)->ptr_depth;
        }

        visit(call_args->stmts[i]);
        enum data_type r_dt = last_dt;
        uint64_t r_indir_lvl = last_indir_lvl;

        string_as_char_ptr(&r_dt, &r_indir_lvl);

        bool pointer_arg = l_indir_lvl > 0 &&
            (pointers_compatible(l_dt, l_indir_lvl, r_dt, r_indir_lvl) ||
             is_null_pointer_constant(call_args->stmts[i]));

        if (pointer_arg)
            continue;

        /* Value converted to `bool` is made 0 or 1 by parser. */
        if (l_dt == D_T_BOOL && l_indir_lvl == 0 && r_indir_lvl == 0 && data_type_is_integral(r_dt))
            continue;

        if (l_dt != r_dt)
            weak_compile_error(
                call_args->stmts[i]->line_no,
                call_args->stmts[i]->col_no,
                "For argument `%s` got %s, but %s expected",
                decl_name(fun_args->stmts[i]),
                data_type_to_string(r_dt),
                data_type_to_string(l_dt)
            );

        if (l_indir_lvl != r_indir_lvl)
            weak_compile_error(
                ast->line_no,
                ast->col_no,
                "Indirection level mismatch (%d vs %d)",
                l_indir_lvl,
                r_indir_lvl
            );
    }
    last_dt = fun->data_type;
    last_indir_lvl = fun->ptr_depth;
}

static void visit_fn_decl(struct ast_node *ast)
{
    struct ast_fn_decl *decl = ast->ast;
    enum data_type dt = decl->data_type;
    if (decl->body == NULL) { /* Function prototype. */
        ast_storage_push_typed(&storage, decl->name, D_T_FUNC, decl->ptr_depth, ast);
        return;
    }
    ast_storage_start_scope(&storage);
    /* This is to have function in recursive calls. */
    ast_storage_push_typed(&storage, decl->name, D_T_FUNC, decl->ptr_depth, ast);
    /* Don't just visit compound AST, which creates and terminates scope. */
    struct ast_compound *args = decl->args->ast;
    for (uint64_t i = 0; i < args->size; ++i)
        visit(args->stmts[i]);

    last_return_dt = D_T_UNKNOWN;
    last_return_null = 0;
    visit(decl->body);
    bool string_ret = last_return_dt == D_T_STRING && dt == D_T_CHAR && decl->ptr_depth == 1;
    /* Reaching the end of main() returns 0 (C11, 5.1.2.2.3). */
    string_ret |= last_return_dt == D_T_UNKNOWN;
    /* `void *` converts to any pointer. */
    string_ret |= decl->ptr_depth > 0 && (dt == D_T_VOID || last_return_dt == D_T_VOID);
    string_ret |= decl->ptr_depth > 0 && last_return_null;

    /* Value converted to `bool` is made 0 or 1 by parser. */
    string_ret |= dt == D_T_BOOL && decl->ptr_depth == 0 && data_type_is_integral(last_return_dt);

    if (dt != D_T_VOID && dt != last_return_dt && !string_ret)
        weak_compile_error(
            ast->line_no,
            ast->col_no,
            "Cannot return %s instead of %s",
            data_type_to_string(last_return_dt),
            data_type_to_string(dt)
        );
    ast_storage_end_scope(&storage);
    /* This is to have function outside. */
    ast_storage_push_typed(&storage, decl->name, D_T_FUNC, decl->ptr_depth, ast);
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
    case AST_MEMBER: /* Unused... Or should be used? */
    case AST_STRUCT_DECL: /* Unused... Or should be used? */
    case AST_BREAK_STMT: /* Unused. */
    case AST_GOTO_STMT: /* Unused. */
    case AST_LABEL_STMT: /* Unused. */
    case AST_CONTINUE_STMT: /* Unused. */
        break;
    case AST_CHAR:
        visit_char();
        break;
    case AST_INT:
        visit_num();
        break;
    case AST_FLOAT:
        visit_float();
        break;
    case AST_STRING:
        visit_string();
        break;
    case AST_BOOL:
        visit_bool();
        break;
    case AST_SYMBOL:
        visit_symbol(ast);
        break;
    case AST_VAR_DECL:
        visit_var_decl(ast);
        break;
    case AST_ARRAY_DECL:
        visit_array_decl(ast);
        break;
    case AST_BINARY:
        visit_binary(ast);
        break;
    case AST_PREFIX_UNARY:
    case AST_POSTFIX_UNARY: /* Fall through. */
        visit_unary(ast);
        break;
    case AST_ARRAY_ACCESS:
        visit_array_access(ast);
        break;
    case AST_IF_STMT:
        visit_if(ast);
        break;
    case AST_CONDITIONAL:
        visit_conditional(ast);
        break;
    case AST_SWITCH_STMT:
        visit_switch(ast);
        break;
    case AST_CASE_STMT:
        visit_case(ast);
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
    case AST_COMPOUND_STMT:
        visit_compound(ast);
        break;
    case AST_FUNCTION_DECL:
        visit_fn_decl(ast);
        break;
    case AST_FUNCTION_CALL:
        visit_fn_call(ast);
        break;
    case AST_IMPLICIT_CAST:
        visit_implicit_cast(ast);
        break;
    default: {
        enum ast_type t = ast->type;
        weak_unreachable("Unknown AST type (%d, %s).", t, ast_type_to_string(t));
    }
    }
}

void ana_type(struct ast_node *root)
{
    init();
    visit(root);
    reset();
}
