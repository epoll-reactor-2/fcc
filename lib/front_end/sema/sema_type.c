/* sema_type.c - Adding type information to the AST.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/ast/ast.h"
#include "front_end/anal/ast_storage.h"
#include "front_end/anal/fn_storage.h"
#include "front_end/sema/sema.h"
#include "util/unreachable.h"
#include <assert.h>

static enum data_type fn_ret_type;
static enum data_type last_type;
static uint16_t       last_ptr_depth;

static fn_storage_t       fn_storage;
static struct ast_storage storage;

static void init()
{
    fn_storage_init(&fn_storage);
    ast_storage_init(&storage);
}

static void reset()
{
    fn_storage_free(&fn_storage);
    ast_storage_free(&storage);
    last_type = D_T_UNKNOWN;
    last_ptr_depth = 0;
}

/*
    What to cast?

    Types A, B.

    *) A + B -> A,   or
       A + B -> B    to a bigger type.

    *) A a
       B b

       a = b, or
       b = r

    *) A f() {
           return B -> A
       }

    *) void f(A) { / * ... * / }
       B b = / * ... * /
       f(b -> A)

    *) A    f()  { / * ... * / }
       B    g()  { / * ... * / }
       void h(A) { / * ... * / }

       h(g() -> (B -> A))

    *) A arr[...]
       arr[A -> B]
*/

/*
    Example

    return (int a) + (float b) + (char c)


     int res = \     <- Result should be stored in int,
                \       cast to int.
                 \
                  +     <- float contains more information, than int,
                 / \       cast to float.
                /   \
           (int a)   \
                      \
                      +     <- float is bigger than char,
                     / \       cast to float.
                    /   \
              (float b)  \
                          \
                       (char c)
*/

static void visit(struct ast_node **ast);



/**********************************************
 **             Type selection               **
 **********************************************/
static bool any_of(enum data_type l, enum data_type r, enum data_type which)
{
    return l == which || r == which;
}

static enum data_type type_select_equal_size(enum data_type l, enum data_type r)
{
    /* Cast to more precise type. */
    if (any_of(l, r, D_T_FLOAT))
        return D_T_FLOAT;

    /* Cast to wider type. */
    if (any_of(l, r, D_T_INT) && any_of(l, r, D_T_CHAR))
        return D_T_INT;

    /* Cast to wider type. */
    if (any_of(l, r, D_T_INT) && any_of(l, r, D_T_BOOL))
        return D_T_INT;

    /* Both are 1 byte wide, promote to int. */
    if (any_of(l, r, D_T_CHAR) && any_of(l, r, D_T_BOOL))
        return D_T_INT;

    weak_unreachable(
        "Unknown pair of types: %s and %s",
        data_type_to_string(l),
        data_type_to_string(r)
    );
}

static enum data_type type_select(enum data_type l, enum data_type r)
{
    if (data_type_size[l] ==
        data_type_size[r])
        return type_select_equal_size(l, r);

    if (data_type_size[l] >
        data_type_size[r])
        return l;
    else
        return r;
}

/**********************************************
 **          Integral conversions            **
 **********************************************/
static bool type_is_integral(enum data_type dt)
{
    return dt == D_T_CHAR || dt == D_T_INT;
}

static bool type_is_arithmetic(enum data_type dt)
{
    switch (dt) {
    case D_T_INT:
    case D_T_CHAR:
    case D_T_FLOAT:
    case D_T_BOOL:
        return 1;
    default:
        return 0;
    }
}

static bool type_is_assign_op(enum token_type op)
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

static bool type_is_cmp_op(enum token_type op)
{
    switch (op) {
    case TOK_LE:
    case TOK_LT:
    case TOK_GE:
    case TOK_GT:
    case TOK_EQ:
    case TOK_NEQ:
    case TOK_OR:
    case TOK_AND:
        return 1;
    default:
        return 0;
    }
}


static bool type_integral_convertible(
    enum data_type from, uint16_t from_ptr,
    enum data_type to,   uint16_t to_ptr
) {
    return from_ptr == 0 && to_ptr == 0 && from != to
        && type_is_integral(from)
        && type_is_integral(to);
}

static void type_cast_to(struct ast_node **ast, enum data_type to)
{
    struct ast_node *old = *ast;

    *ast = ast_implicit_cast_init(to, old, old->line_no, old->col_no);
}

/* `char` is not usable as boolean condition or array index
   directly, so promote it to `int`. */
static void type_promote_char(struct ast_node **ast)
{
    if (last_ptr_depth == 0 && last_type == D_T_CHAR) {
        type_cast_to(ast, D_T_INT);
        last_type = D_T_INT;
    }
}

/**********************************************
 **           Typed expressions              **
 **********************************************/
static void visit_char  () { last_type = D_T_CHAR;   last_ptr_depth = 0; }
static void visit_num   () { last_type = D_T_INT;    last_ptr_depth = 0; }
static void visit_float () { last_type = D_T_FLOAT;  last_ptr_depth = 0; }
static void visit_string() { last_type = D_T_STRING; last_ptr_depth = 0; }
static void visit_bool  () { last_type = D_T_BOOL;   last_ptr_depth = 0; }

static void visit_symbol(struct ast_node *ast)
{
    struct ast_sym          *sym  = ast->ast;
    struct ast_storage_decl *decl = ast_storage_lookup(&storage, sym->value);

    if (!decl) {
        last_type = D_T_UNKNOWN;
        last_ptr_depth = 0;
        return;
    }

    last_type = decl->data_type;
    last_ptr_depth = decl->ptr_depth;
}

static void visit_unary(struct ast_node *ast)
{
    struct ast_unary *unary = ast->ast;

    visit(&unary->operand);

    switch (unary->op) {
    case TOK_STAR: /* Dereference. */
        if (last_ptr_depth > 0)
            --last_ptr_depth;
        break;
    case TOK_BIT_AND: /* Address. */
        ++last_ptr_depth;
        break;
    case TOK_MINUS:
    case TOK_TILDE: /* Fall through. */
        /* Integral promotion of operand. */
        if (last_ptr_depth == 0 && (last_type == D_T_CHAR || last_type == D_T_BOOL)) {
            type_cast_to(&unary->operand, D_T_INT);
            last_type = D_T_INT;
        }
        break;
    case TOK_NOT:
        last_type = D_T_INT;
        last_ptr_depth = 0;
        break;
    default:
        break;
    }
}

static void visit_conditional(struct ast_node *ast)
{
    struct ast_conditional *cond = ast->ast;

    visit(&cond->condition);
    type_promote_char(&cond->condition);

    visit(&cond->lhs);
    enum data_type l    = last_type;
    uint16_t       lptr = last_ptr_depth;
    visit(&cond->rhs);
    enum data_type r    = last_type;
    uint16_t       rptr = last_ptr_depth;

    last_type = l;
    last_ptr_depth = lptr;

    /* Both operands are converted to common type. */
    if (l == r || lptr || rptr || !type_is_arithmetic(l) || !type_is_arithmetic(r))
        return;

    last_type = type_select(l, r);

    if (l != last_type)
        type_cast_to(&cond->lhs, last_type);
    if (r != last_type)
        type_cast_to(&cond->rhs, last_type);
}

static void visit_switch(struct ast_node *ast)
{
    struct ast_switch *stmt = ast->ast;

    visit(&stmt->condition);
    /* Case values are int, condition is promoted as well. */
    if (last_ptr_depth == 0 && (last_type == D_T_CHAR || last_type == D_T_BOOL))
        type_cast_to(&stmt->condition, D_T_INT);

    visit(&stmt->cases);
}

static void visit_case(struct ast_node *ast)
{
    struct ast_case *stmt = ast->ast;

    visit(&stmt->body);
}

static void visit_implicit_cast(struct ast_node *ast)
{
    struct ast_implicit_cast *cast = ast->ast;

    visit(&cast->body);
    last_type = cast->to;
}

static void visit_bin(struct ast_node **ast)
{
    struct ast_binary *bin = (*ast)->ast;

    visit(&bin->lhs);
    enum data_type l    = last_type;
    uint16_t       lptr = last_ptr_depth;
    visit(&bin->rhs);
    enum data_type r    = last_type;
    uint16_t       rptr = last_ptr_depth;

    /* Assigned value is converted to the type of variable. */
    if (type_is_assign_op(bin->op)) {
        if (type_integral_convertible(r, rptr, l, lptr))
            type_cast_to(&bin->rhs, l);
        last_type = l;
        last_ptr_depth = lptr;
        return;
    }

    /* Integral promotion: char operand is widened to int. */
    if (lptr == 0 && rptr == 0 && l != r &&
        type_is_integral(l) && type_is_integral(r)) {
        type_cast_to(l == D_T_CHAR ? &bin->lhs : &bin->rhs, D_T_INT);
        last_type = D_T_INT;
        last_ptr_depth = 0;
        return;
    }

    last_ptr_depth = lptr;

    /* Comparison of chars or floats yields int,
       the same as type analyzer assumes. */
    if (l == r && lptr == 0 && rptr == 0 && type_is_cmp_op(bin->op) &&
        (l == D_T_CHAR || l == D_T_FLOAT)) {
        last_type = D_T_INT;
        return;
    }

    if (l == r || lptr || rptr || !type_is_arithmetic(l) || !type_is_arithmetic(r))
        return;

    struct ast_node *old = *ast;

    last_type = type_select(l, r);

    *ast = ast_implicit_cast_init(
        last_type,
        old,
        old->line_no,
        old->col_no
    );

    // ast_node_cleanup(old);
}

static void visit_return(struct ast_node *ast)
{
    struct ast_ret *ret = ast->ast;
    if (!ret->op)
        return;

    visit(&ret->op);

    if (ret->op->type == AST_IMPLICIT_CAST) {
        struct ast_implicit_cast *cast = ret->op->ast;
        cast->to = fn_ret_type;
        return;
    }

    if (last_type != fn_ret_type) {
        ret->op = ast_implicit_cast_init(
            fn_ret_type, /* Maybe introduce such term as "compatible types" */
            ret->op,     /* and determine, can we or not do conversion.     */
            ret->op->line_no,
            ret->op->col_no
        );
    }
}

static void visit_fn_call(struct ast_node *ast)
{
    struct ast_fn_call  *stmt      = ast->ast;
    struct ast_fn_decl  *fn        = fn_storage_lookup(&fn_storage, stmt->name);

    if (!fn)
        weak_fatal_error("`%s` function lookup failed", stmt->name);

    struct ast_compound *fn_args   = fn->args->ast;
    struct ast_compound *call_args = stmt->args->ast;

    if (call_args->size != fn_args->size)
        weak_fatal_error(
            "Mismatch between args count of stored function and "
            "call to it. Please run anal/fn_anal.c."
        );

    for (uint64_t i = 0; i < fn_args->size; ++i) {
        visit(&call_args->stmts[i]);
        enum data_type l = last_type;
        // enum data_type r = fn->args[i];
        struct ast_var_decl *decl = fn_args->stmts[i]->ast;
        enum data_type r = decl->dt;

        if (l == r)
            continue;

        struct ast_node **a = &call_args->stmts[i];
        *a = ast_implicit_cast_init(
            r, /* We cast to declared function return ty.e */
            (*a),
            (*a)->line_no,
            (*a)->col_no
        );
    }

    last_type = fn->data_type;
    last_ptr_depth = 0;
}

static void visit_array_access(struct ast_node *ast)
{
    struct ast_array_access *access  = ast->ast;
    struct ast_compound     *indices = access->indices->ast;
    struct ast_storage_decl *decl    = ast_storage_lookup(&storage, access->name);

    for (uint64_t i = 0; i < indices->size; ++i) {
        visit(&indices->stmts[i]);
        type_promote_char(&indices->stmts[i]);
    }

    if (!decl) {
        last_type = D_T_UNKNOWN;
        last_ptr_depth = 0;
        return;
    }

    last_type = decl->data_type;

    /* Arrays are stored with an extra indirection level,
       see visit_array_decl(). */
    last_ptr_depth = decl->ptr_depth >= indices->size
        ? decl->ptr_depth - indices->size
        : 0;
}

/**********************************************
 **          Tree traversal only             **
 **********************************************/
static void visit_compound(struct ast_node *ast)
{
    struct ast_compound *compound = ast->ast;

    ast_storage_start_scope(&storage);
    for (uint64_t i = 0; i < compound->size; ++i)
        visit(&compound->stmts[i]);
    ast_storage_end_scope(&storage);
}

static void visit_if(struct ast_node *ast)
{
    struct ast_if *stmt = ast->ast;

    visit(&stmt->condition);
    type_promote_char(&stmt->condition);

    visit(&stmt->body);
    if (stmt->else_body)
        visit(&stmt->else_body);
}

static void visit_while(struct ast_node *ast)
{
    struct ast_while *stmt = ast->ast;

    visit(&stmt->cond);
    type_promote_char(&stmt->cond);
    visit(&stmt->body);
}

static void visit_do_while(struct ast_node *ast)
{
    struct ast_do_while *stmt = ast->ast;

    visit(&stmt->body);
    visit(&stmt->condition);
    type_promote_char(&stmt->condition);
}

static void visit_for(struct ast_node *ast)
{
    struct ast_for *stmt = ast->ast;

    if (stmt->init)
        visit(&stmt->init);

    if (stmt->condition) {
        visit(&stmt->condition);
        type_promote_char(&stmt->condition);
    }

    if (stmt->increment)
        visit(&stmt->increment);

    visit(&stmt->body);
}

static void visit_for_range(struct ast_node *ast)
{
    struct ast_for_range *stmt = ast->ast;
    /* Maybe there is nothing to check in the
       header of this statement. Iterator only
       should be declared. */
    visit(&stmt->iter);
    visit(&stmt->body);
}

static void visit_fn_decl(struct ast_node *ast)
{
    struct ast_fn_decl *decl = ast->ast;
    fn_ret_type = decl->data_type;

    fn_storage_push(&fn_storage, decl->name, decl);

    /* Arguments are visible only inside the function. */
    ast_storage_start_scope(&storage);

    /* Don't visit arguments as compound statement, which
       opens and closes its own scope. */
    struct ast_compound *args = decl->args->ast;
    if (args)
        for (uint64_t i = 0; i < args->size; ++i)
            visit(&args->stmts[i]);

    if (decl->body)
        visit(&decl->body);

    ast_storage_end_scope(&storage);
}

static void visit_decl(struct ast_node *ast)
{
    struct ast_var_decl *decl = ast->ast;

    if (decl->body) {
        visit(&decl->body);

        if (type_integral_convertible(last_type, last_ptr_depth, decl->dt, decl->ptr_depth))
            type_cast_to(&decl->body, decl->dt);
    }

    ast_storage_push_typed(&storage, decl->name, decl->dt, decl->ptr_depth, ast);
    last_type = decl->dt;
    last_ptr_depth = decl->ptr_depth;
}

static void visit_array_decl(struct ast_node *ast)
{
    struct ast_array_decl *decl  = ast->ast;
    struct ast_compound   *arity = decl->arity->ast;

    /* Array name is not a scalar, so account each
       dimension as one more indirection level. This
       prevents integral conversions applied to it. */
    ast_storage_push_typed(
        &storage, decl->name, decl->dt,
        decl->ptr_depth + arity->size, ast
    );
    last_type = decl->dt;
    last_ptr_depth = decl->ptr_depth + arity->size;
}

static void visit(struct ast_node **ast)
{
    assert(ast);

    switch ((*ast)->type) {
    /* Literals. */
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
    /* Only for full tree traversal. */
    case AST_COMPOUND_STMT:
        visit_compound(*ast);
        break;
    case AST_FUNCTION_DECL:
        visit_fn_decl(*ast);
        break;
    case AST_FOR_STMT:
        visit_for(*ast);
        break;
    case AST_FOR_RANGE_STMT:
        visit_for_range(*ast);
        break;
    case AST_IF_STMT:
        visit_if(*ast);
        break;
    case AST_SWITCH_STMT:
        visit_switch(*ast);
        break;
    case AST_CASE_STMT:
        visit_case(*ast);
        break;
    case AST_CONDITIONAL:
        visit_conditional(*ast);
        break;
    case AST_WHILE_STMT:
        visit_while(*ast);
        break;
    case AST_DO_WHILE_STMT:
        visit_do_while(*ast);
        break;
    /* Expressions. */
    case AST_SYMBOL:
        visit_symbol(*ast);
        break;
    case AST_PREFIX_UNARY:
    case AST_POSTFIX_UNARY:
        visit_unary(*ast);
        break;
    case AST_IMPLICIT_CAST:
        visit_implicit_cast(*ast);
        break;
    case AST_BINARY:
        visit_bin(ast);
        break;
    case AST_VAR_DECL:
        visit_decl(*ast);
        break;
    case AST_ARRAY_DECL:
        visit_array_decl(*ast);
        break;
    case AST_RETURN_STMT:
        visit_return(*ast);
        break;
    case AST_FUNCTION_CALL:
        visit_fn_call(*ast);
        break;
    case AST_ARRAY_ACCESS:
        visit_array_access(*ast);
        break;
    /* Ignore. */
    default:
        last_type = D_T_UNKNOWN;
        last_ptr_depth = 0;
        break;
    }
}

/**********************************************
 **               Driver code                **
 **********************************************/
void sema_type(struct ast_node **ast)
{
    init();
    visit(ast);
    reset();
}
