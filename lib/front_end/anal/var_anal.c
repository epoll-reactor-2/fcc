/* var_anal.c - Variable issues detector.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/anal/anal.h"
#include "front_end/anal/ast_storage.h"
#include "front_end/ast/ast.h"
#include "util/diagnostic.h"
#include "util/unreachable.h"
#include "util/vector.h"
#include <assert.h>
#include <string.h>

typedef vector_t         (struct ast_node *)  ast_array_t;
typedef vector_t(vector_t(struct ast_node *)) ast_usage_stack_t;

static struct ast_storage storage;

static ast_usage_stack_t usages = {0};

static void use_start_scope()
{
    vector_emplace_back(usages);
}

static void use_end_scope()
{
    vector_erase(usages, usages.count - 1);
}

static void init()
{
    /* Initialize first stack entry for the first
       scope depth. */
    use_start_scope();
    ast_storage_init(&storage);
}

static void reset()
{
    vector_foreach(usages, i) {
        vector_free(usages.data[i]);
    }
    vector_free(usages);
    ast_storage_free(&storage);
}

static void collect_ast(struct ast_node *ast)
{
    vector_push_back(vector_back(usages), ast);
}

static bool is_assignment_op(enum token_type e)
{
    switch (e) {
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
        return true;
    default:
        return false;
    }
}

/* This used in functions
   ast_assert_declared() for symbols, function calls and array access statements,
   ast_assert_not_declared() for all declarations. */
static const char *ast_decl_or_expr_to_string(struct ast_node *ast)
{
    switch (ast->type) {
    case AST_FUNCTION_CALL:
    case AST_FUNCTION_DECL:
        return "Function";
    case AST_ARRAY_DECL:
    case AST_ARRAY_ACCESS:
        return "Array";
    case AST_VAR_DECL:
    case AST_SYMBOL:
        return "Variable";
    default:
        weak_unreachable(
            "Expected variable or function AST, got `%s`.",
            ast_type_to_string(ast->type)
        );
    }
}

static void add_use(struct ast_node *ast, bool is_write)
{
    void (*usage_add_fun)(struct ast_storage *, const char *) = is_write
        ? ast_storage_add_write_use
        : ast_storage_add_read_use;

    switch (ast->type) {
    case AST_FUNCTION_CALL: {
        struct ast_fn_call *stmt = ast->ast;
        if (stmt->callee) {
            break;
        }
        usage_add_fun(&storage, stmt->name);
        break;
    }
    case AST_SYMBOL: {
        struct ast_sym *sym = ast->ast;
        /* Local of statement expression, whose scope is ended. */
        if (!ast_storage_lookup(&storage, sym->value)) {
            break;
        }
        usage_add_fun(&storage, sym->value);
        break;
    }
    case AST_ARRAY_ACCESS: {
        struct ast_array_access *access = ast->ast;
        /* Store through pointer `p[i] = v` writes pointed object,
           but reads pointer itself. */
        struct ast_storage_decl *decl = ast_storage_lookup(&storage, access->name);
        if (!decl) {
            break;
        }
        if (is_write && decl && decl->ast->type != AST_ARRAY_DECL) {
            usage_add_fun = ast_storage_add_read_use;
        }
        usage_add_fun(&storage, access->name);
        break;
    }
    case AST_PREFIX_UNARY:
    case AST_POSTFIX_UNARY: {
        /* Value of `++var` or `var++` (as in `*p++`, `f(i++)`) is
           read of var. Just `var++;` statement is only write. */
        struct ast_unary *unary = ast->ast;
        if (!is_write && (unary->op == TOK_INC || unary->op == TOK_DEC)) {
            add_use(unary->operand, is_write);
        }
        break;
    }
    case AST_MEMBER: {
        struct ast_member *member = ast->ast;
        if (member->structure->type == AST_SYMBOL) {
            struct ast_sym *sym = member->structure->ast;
            if (!ast_storage_lookup(&storage, sym->value)) {
                break;
            }
            usage_add_fun(&storage, sym->value);
        }
        /* Otherwise it can be unary statement like
           *(var).member. */
    }
    default:
        break;
    }
}

static void use_add_read(struct ast_node *ast)
{
    add_use(ast, /*is_write=*/false);
}

static void use_add_write(struct ast_node *ast)
{
    add_use(ast, /*is_write=*/true);
}

static void uses_mark_top_scope_as_read()
{
    for (uint64_t i = 0; i < vector_back(usages).count; ++i) {
        use_add_read(vector_back(usages).data[i]);
    }
}

static void assert_is_declared(const char *name, struct ast_node *loc)
{
    if (ast_storage_lookup(&storage, name)) {
        return;
    }
    weak_compile_error(
        loc->line_no,
        loc->col_no,
        "%s `%s` not found",
        ast_decl_or_expr_to_string(loc), name
    );
}

static enum ast_storage_class decl_storage(struct ast_node *ast)
{
    switch (ast->type) {
    case AST_VAR_DECL:      return ((struct ast_var_decl *) ast->ast)->storage;
    case AST_ARRAY_DECL:    return ((struct ast_array_decl *) ast->ast)->storage;
    case AST_FUNCTION_DECL: return ((struct ast_fn_decl *) ast->ast)->storage;
    default:                return AST_STORAGE_AUTO;
    }
}

static void assert_is_not_declared(const char *name, struct ast_node *loc)
{
    struct ast_storage_decl *decl = ast_storage_lookup(&storage, name);

    if (!decl) {
        return;
    }
    /* Declaration of outer scope is hidden. */
    if (decl->depth != storage.scope_depth) {
        return;
    }
    /* Object, which is defined elsewhere, may be declared again. */
    if (decl_storage(decl->ast) == AST_STORAGE_EXTERN || decl_storage(loc) == AST_STORAGE_EXTERN) {
        return;
    }

    weak_compile_error(
        loc->line_no,
        loc->col_no,
        "%s `%s` already declared at line %u, column %u",
        ast_decl_or_expr_to_string(loc), name,
        decl->ast->line_no,
        decl->ast->col_no
    );
}

/* Declaration may be in other file than visited node,
   like static variable of included header. */
static const char *enter_decl_file(struct ast_node *decl)
{
    const char *file = weak_source_filename();
    if (decl->file) {
        weak_set_source_filename(decl->file);
    }
    return file;
}

void make_unused_var_analysis()
{
    ast_storage_decl_array_t set = {0};
    ast_storage_current_scope_uses(&storage, &set);

    for (uint64_t i = 0; i < set.count; ++i) {
        struct ast_storage_decl *use = set.data[i];
        bool is_func = use->ast->type == AST_FUNCTION_DECL;
        /* __attribute__ ((unused)) */
        if (use->ast->attr_unused) {
            continue;
        }
        if (!is_func && use->read_uses == 0) {
            const char *file = enter_decl_file(use->ast);
            weak_compile_warn(
                use->ast->line_no,
                use->ast->col_no,
                "Variable `%s` %s",
                use->name,
                use->write_uses ? "written, but never read" : "is never used"
            );
            weak_set_source_filename(file);
        }
    }

    vector_free(set);
}

/* See ana_set_whole_program(). */
bool ana_whole_program = true;

void ana_set_whole_program(bool whole)
{
    ana_whole_program = whole;
}

void make_unused_var_and_func_analysis()
{
    ast_storage_decl_array_t set = {0};
    ast_storage_current_scope_uses(&storage, &set);

    for (uint64_t i = 0; i < set.count; ++i) {
        struct ast_storage_decl *use = set.data[i];
        bool is_func = use->ast->type == AST_FUNCTION_DECL;
        bool is_main_func = false;
        if (is_func) {
            struct ast_fn_decl *decl = use->ast->ast;
            is_main_func = !strcmp(decl->name, "main");
            /* Prototype is just a declaration, function may
               be used in other translation unit. */
            if (!decl->body || decl->is_inline ||
                (!ana_whole_program && decl->storage != AST_STORAGE_STATIC)) {
                continue;
            }
        }
        /* __attribute__ ((unused)) */
        if (use->ast->attr_unused) {
            continue;
        }
        /* Object may be used in other translation unit. */
        if (decl_storage(use->ast) == AST_STORAGE_EXTERN) {
            continue;
        }
        if (decl_storage(use->ast) == AST_STORAGE_GLOBAL && !ana_whole_program) {
            continue;
        }
        if (!is_main_func && use->read_uses == 0) {
            const char *file = enter_decl_file(use->ast);
            weak_compile_warn(
                use->ast->line_no,
                use->ast->col_no,
                "%s `%s` %s",
                is_func ? "Function" : "Variable",
                use->name,
                use->write_uses ? "written, but never read" : "is never used"
            );
            weak_set_source_filename(file);
        }
    }

    vector_free(set);
}

static void visit(struct ast_node *ast);

static void visit_symbol(struct ast_node *ast)
{
    struct ast_sym *sym = ast->ast;
    assert_is_declared(sym->value, ast);

    /* Function designator: function is used. */
    struct ast_storage_decl *decl = ast_storage_lookup(&storage, sym->value);
    if (decl && decl->ast->type == AST_FUNCTION_DECL) {
        use_add_read(ast);
    }

    collect_ast(ast);
    /* We will decide if there is write use of this statement
       inside binary/unary operator logic.  */
}

static void visit_var_decl(struct ast_node *ast)
{
    struct ast_var_decl *decl = ast->ast;
    assert_is_not_declared(decl->name, ast);
    ast_storage_push(&storage, decl->name, ast);
    if (decl->body) {
        visit(decl->body);
        /* Initializer value is read: `long r = q`. */
        use_add_read(decl->body);
    }
}

static void visit_array_decl(struct ast_node *ast)
{
    struct ast_array_decl *decl = ast->ast;
    assert_is_not_declared(decl->name, ast);
    ast_storage_push(&storage, decl->name, ast);

    /* Initializer of object with static storage:
       `offset = value` entries. */
    if (decl->body && decl->body->type == AST_COMPOUND_STMT) {
        struct ast_compound *entries = decl->body->ast;
        for (uint64_t i = 0; i < entries->size; ++i) {
            struct ast_node *e = entries->stmts[i];
            if (e->type == AST_BINARY) {
                struct ast_binary *binary = e->ast;
                visit(binary->rhs);
            }
        }
    }
}

static void visit_binary(struct ast_node *ast)
{
    struct ast_binary *stmt = ast->ast;
    visit(stmt->lhs);
    visit(stmt->rhs);

    /* Only left hand side can be writeable. */
    if (is_assignment_op(stmt->op)) {
        use_add_write(stmt->lhs);
    } else {
        use_add_read(stmt->lhs);
    }
    use_add_read(stmt->rhs);
}

static void visit_unary(struct ast_node *ast)
{
    struct ast_unary *stmt = ast->ast;
    struct ast_node *op = stmt->operand;

    /* Arithmetic operators accept any expression. */
    switch (stmt->op) {
    case TOK_MINUS: /* -expr */
    case TOK_NOT: /* !expr */
    case TOK_TILDE: /* ~expr */
        visit(op);
        use_add_read(op);
        return;
    default:
        break;
    }

    bool is_var = false;
    is_var |= op->type == AST_SYMBOL; /* *var */
    is_var |= op->type == AST_ARRAY_ACCESS; /* *var[0] */
    is_var |= op->type == AST_MEMBER; /* *var.field */
    is_var |= op->type == AST_PREFIX_UNARY; /* *(*var) */
    /* Pointer to dereference may be any expression. */
    is_var |= stmt->op == TOK_STAR || stmt->op == TOK_BIT_AND;
    if (!is_var) {
        weak_compile_error(
            ast->line_no,
            ast->col_no,
            "Variable as argument of unary operator expected"
        );
    }

    switch (stmt->op) {
    case TOK_INC: /* ++var */
    case TOK_DEC: /* --var */
        use_add_write(op);
        break;
    case TOK_STAR: /* *var */
    case TOK_BIT_AND: /* &var */
        use_add_read(op);
        break;
    default:
        weak_unreachable("Unknown unary operator `%s`.", tok_to_string(stmt->op));
    }
    visit(op);
}

/* \todo: What if (*mem_ptr)[0][1][2]? */
static void visit_array_access(struct ast_node *ast)
{
    struct ast_array_access *stmt = ast->ast;
    collect_ast(ast);
    assert(stmt->indices->type == AST_COMPOUND_STMT);
    /* Indices are expressions, not statements of block. Their
       values are read: `a[j++]`. */
    struct ast_compound *indices = stmt->indices->ast;
    for (uint64_t i = 0; i < indices->size; ++i) {
        visit(indices->stmts[i]);
        use_add_read(indices->stmts[i]);
    }
}

static void visit_member(struct ast_node *ast)
{
    collect_ast(ast);
}

static void visit_if(struct ast_node *ast)
{
    struct ast_if *stmt = ast->ast;
    use_start_scope();
    visit(stmt->cond);
    uses_mark_top_scope_as_read();
    use_end_scope();
    visit(stmt->body);
    if (stmt->else_body) {
        visit(stmt->else_body);
    }
}

static void visit_conditional(struct ast_node *ast)
{
    struct ast_conditional *stmt = ast->ast;
    visit(stmt->cond);
    use_add_read(stmt->cond);
    visit(stmt->lhs);
    use_add_read(stmt->lhs);
    visit(stmt->rhs);
    use_add_read(stmt->rhs);
}

static void visit_switch(struct ast_node *ast)
{
    struct ast_switch *stmt = ast->ast;
    use_start_scope();
    visit(stmt->cond);
    uses_mark_top_scope_as_read();
    use_end_scope();
    visit(stmt->cases);
}

static void visit_case(struct ast_node *ast)
{
    struct ast_case *stmt = ast->ast;
    visit(stmt->body);
}

static void visit_for(struct ast_node *ast)
{
    struct ast_for *stmt = ast->ast;
    ast_storage_start_scope(&storage);
    if (stmt->init) {
        visit(stmt->init);
    }
    if (stmt->cond) {
        use_start_scope();
        visit(stmt->cond);
        uses_mark_top_scope_as_read();
        use_end_scope();
    }
    if (stmt->increment) {
        visit(stmt->increment);
    }
    visit(stmt->body);
    ast_storage_end_scope(&storage);
}

static void visit_while(struct ast_node *ast)
{
    struct ast_while *stmt = ast->ast;
    use_start_scope();
    visit(stmt->cond);
    uses_mark_top_scope_as_read();
    use_end_scope();
    visit(stmt->body);
}

static void visit_do_while(struct ast_node *ast)
{
    struct ast_do_while *stmt = ast->ast;
    use_start_scope();
    visit(stmt->cond);
    uses_mark_top_scope_as_read();
    use_end_scope();
    visit(stmt->body);
}

static void visit_return(struct ast_node *ast)
{
    struct ast_ret *stmt = ast->ast;
    if (stmt->op) {
        visit(stmt->op);
        use_add_read(stmt->op);
    }
}

/* Expression may change something, so it is evaluated not
   only for its value. */
static bool has_side_effect(struct ast_node *ast)
{
    switch (ast->type) {
    case AST_CHAR:
    case AST_INT:
    case AST_FLOAT:
    case AST_STRING:
    case AST_BOOL:
    case AST_SYMBOL:
        return false;
    case AST_BINARY: {
        struct ast_binary *stmt = ast->ast;
        return is_assignment_op(stmt->op) ||
               has_side_effect(stmt->lhs) ||
               has_side_effect(stmt->rhs);
    }
    case AST_PREFIX_UNARY:
    case AST_POSTFIX_UNARY: {
        struct ast_unary *stmt = ast->ast;
        return stmt->op == TOK_INC ||
               stmt->op == TOK_DEC ||
               has_side_effect(stmt->operand);
    }
    case AST_ARRAY_ACCESS: {
        struct ast_compound *indices = ((struct ast_array_access *) ast->ast)->indices->ast;
        for (uint64_t i = 0; i < indices->size; ++i) {
            if (has_side_effect(indices->stmts[i])) {
                return true;
            }
        }
        return false;
    }
    case AST_MEMBER: {
        struct ast_member *stmt = ast->ast;
        return has_side_effect(stmt->structure);
    }
    case AST_CONDITIONAL: {
        struct ast_conditional *stmt = ast->ast;
        return has_side_effect(stmt->cond) ||
               has_side_effect(stmt->lhs) ||
               has_side_effect(stmt->rhs);
    }
    case AST_IMPLICIT_CAST: {
        struct ast_implicit_cast *stmt = ast->ast;
        return has_side_effect(stmt->body);
    }
    case AST_COMPOUND_STMT: {
        struct ast_compound *stmt = ast->ast;
        if (!stmt->is_comma) {
            return true;
        }
        for (uint64_t i = 0; i < stmt->size; ++i) {
            if (has_side_effect(stmt->stmts[i])) {
                return true;
            }
        }
        return false;
    }
    default:
        /* Function calls, statements, declarations. */
        return true;
    }
}

/* Statement `a;` computes value and does nothing with it.
   Used for (void) a, which is fictional use of `a`. */
static void visit_stmt(struct ast_node *ast)
{
    visit(ast);

    if (ast->void_cast || has_side_effect(ast)) {
        return;
    }

    weak_compile_warn(ast->line_no, ast->col_no, "Expression result is unused");
    /* Variable is still used, warn only once. */
    use_add_read(ast);
}

static void visit_compound(struct ast_node *ast)
{
    struct ast_compound *stmt = ast->ast;
    ast_storage_start_scope(&storage);
    for (uint64_t i = 0; i < stmt->size; ++i) {
        /* Value of comma expression is its last operand. */
        if (stmt->is_comma) {
            visit(stmt->stmts[i]);
        } else {
            visit_stmt(stmt->stmts[i]);
        }
    }
    make_unused_var_and_func_analysis();
    ast_storage_end_scope(&storage);
}

/* Function may be declared with prototype before definition. */
static struct ast_fn_decl *lookup_prototype(const char *name)
{
    struct ast_storage_decl *decl = ast_storage_lookup(&storage, name);

    if (!decl || decl->ast->type != AST_FUNCTION_DECL) {
        return NULL;
    }

    return decl->ast->ast;
}

static bool prototype_signature_mismatch(struct ast_fn_decl *lhs, struct ast_fn_decl *rhs)
{
    bool match = lhs->data_type == rhs->data_type;
    struct ast_compound *lhs_args = lhs->args->ast;
    struct ast_compound *rhs_args = rhs->args->ast;
    match &= lhs_args->size == rhs_args->size;

    if (!match) {
        return 1;
    }

    for (uint64_t i = 0; i < lhs_args->size; ++i) {
        if (lhs_args->stmts[i]->type != rhs_args->stmts[i]->type) {
            return 1;
        }
    }

    return 0;
}

static void visit_fn_decl(struct ast_node *ast)
{
    struct ast_fn_decl *decl = ast->ast;
    struct ast_fn_decl *proto = lookup_prototype(decl->name);
    bool prototyped = !!proto;

    /* Asm label prototypes (builtins of prelude) may differ, as
       `char strchr ();` of autoconf does. */
    if (proto && !proto->is_asm_alias && !decl->is_asm_alias &&
        prototype_signature_mismatch(decl, proto)) {
        weak_compile_error(ast->line_no, ast->col_no, "Declaration's signature mismatch");
    }

    if (!decl->body) {
        /* Function may be declared again, also after its
           definition (C11, 6.7.3). */
        struct ast_storage_decl *prev = ast_storage_lookup(&storage, decl->name);
        if (!prototyped && !(prev && prev->ast->type == AST_FUNCTION_DECL)) {
            assert_is_not_declared(decl->name, ast);
        }
        /* Uses of function are counted by the first declaration. */
        if (!ast_storage_lookup(&storage, decl->name)) {
            ast_storage_push(&storage, decl->name, ast);
        }
        return;
    }

    if (!prototyped) {
        assert_is_not_declared(decl->name, ast);
    }

    ast_storage_start_scope(&storage);
    /* This is to have function in recursive calls. Prototype
       is visible already, its uses must not be lost. */
    if (!prototyped) {
        ast_storage_push(&storage, decl->name, ast);
    }
    /* Parameters may have the name of function. */
    ast_storage_start_scope(&storage);
    /* Don't just visit compound AST, which creates and terminates scope. */
    struct ast_compound *args = decl->args->ast;
    for (uint64_t i = 0; i < args->size; ++i) {
        visit(args->stmts[i]);
    }
    visit(decl->body);
    make_unused_var_analysis();
    ast_storage_end_scope(&storage);
    ast_storage_end_scope(&storage);
    /* This is to have function outside. */
    if (!prototyped) {
        ast_storage_push(&storage, decl->name, ast);
    }
}

static void visit_fn_call(struct ast_node *ast)
{
    struct ast_fn_call *stmt = ast->ast;

    if (stmt->callee) {
        visit(stmt->callee);
        use_add_read(stmt->callee);
    } else {
        assert_is_declared(stmt->name, ast);
        use_add_read(ast);
    }

    assert(stmt->args->type == AST_COMPOUND_STMT);
    struct ast_compound *args = stmt->args->ast;
    for (uint64_t i = 0; i < args->size; ++i) {
        visit(args->stmts[i]);
        use_add_read(args->stmts[i]);
    }
}

static void visit_node(struct ast_node *ast);

/* Diagnostics refer to the file of visited node. */
static void visit(struct ast_node *ast)
{
    const char *file = weak_source_filename();
    if (ast->file) {
        weak_set_source_filename(ast->file);
    }
    visit_node(ast);
    /* (void) a is fictional use of `a`. */
    if (ast->void_cast) {
        use_add_read(ast);
    }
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
        break;
    case AST_IMPLICIT_CAST: {
        /* Converted value is read. */
        struct ast_implicit_cast *cast = ast->ast;
        visit(cast->body);
        use_add_read(cast->body);
        break;
    }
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
    case AST_MEMBER:
        visit_member(ast);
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
    default: {
        enum ast_type t = ast->type;
        weak_unreachable("Unknown AST type (%d, %s).", t, ast_type_to_string(t));
    }
    }
}

void ana_var_usage(struct ast_node *root)
{
    init();
    visit(root);
    reset();
}
