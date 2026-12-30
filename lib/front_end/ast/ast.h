/* ast.h - All AST statements.
 * Copyright (C) 2022-2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_FRONTEND_AST_H
#define WEAK_COMPILER_FRONTEND_AST_H

#include <stdbool.h>
#include <stdint.h>
#include "util/compiler.h"
#include "front_end/ast/ast_type.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"


/**********************************************
 **           Storage of declaration         **
 **********************************************/
/** Storage class and linkage (C11, 6.2.2, 6.2.4) of
    declared object or function. Set after initialization
    of declaration AST, AST_STORAGE_AUTO by default. */
enum ast_storage_class {
    /** Local variable, or function with external linkage. */
    AST_STORAGE_AUTO,
    /** File scope object with external linkage. */
    AST_STORAGE_GLOBAL,
    /** File scope object or function with internal
        linkage, or local variable with static storage. */
    AST_STORAGE_STATIC,
    /** Declaration of object, which is defined elsewhere. */
    AST_STORAGE_EXTERN
};

/** \return `static`, `extern` or empty string. */
const char *ast_storage_to_string(enum ast_storage_class storage);


/**********************************************
 **              AST Node                    **
 **********************************************/

/** Typed pointer to AST node of any type.
   
    Each implemented AST node must have methods
    - ast_%name%_init(...)
    - ast_%name%_cleanup(...)
    .
   
    \note Cleanup methods for all AST's located in ast_cleanup.c */
struct sym_attr;

struct ast_node {
    enum ast_type  type;
    void          *ast;
    uint32_t       line_no;
    uint32_t       col_no;
    /** Declaration has __attribute__ ((unused)), so it is
        not reported as unused. */
    bool           attr_unused;
    /** Attributes of symbol of static local object, which name is
        known only to IR generator, or NULL. Owned by node. */
    struct sym_attr *sym_attr;
    /** Expression is operand of `(void)` cast, so its value
        is discarded on purpose. */
    bool           void_cast;
    /** Source file of node, see weak_intern_filename().
        Diagnostics about node refer to it. */
    const char    *file;
};

/** Allocate AST node of given type. */
wur struct ast_node *ast_node_init(enum ast_type type, void *ast, uint32_t line_no, uint32_t col_no);

/** Cleanup whole given AST tree through call
    to proper functions for each node type.
   
    \note Implemented in ast_cleanup.c file because for that
          needed all AST header files. */
void ast_node_cleanup(struct ast_node *ast);

/** Copy expression, which can be evaluated many times instead
    of once.

    \return NULL if expression has side effects (assignment,
            function call etc.) or is not an expression. */
wur struct ast_node *ast_node_clone(const struct ast_node *ast);


/**********************************************
 **              Array access                **
 **********************************************/
struct ast_array_access {
    char            *name;    /** \note Must be dynamically allocated. */
    struct ast_node *indices; /** \note Must be of type ast_compound */
};

wur struct ast_node *ast_array_access_init(
    char            *name,
    struct ast_node *indices,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_array_access_cleanup(struct ast_array_access *ast);


/**********************************************
 **              Array declaration           **
 **********************************************/
struct ast_array_decl {
    /** Data type of array. */
    enum data_type dt;

    /** Variable name.

        \note Must be dynamically allocated. */
    char *name;

    /** Optional type name for arrays of structure type.

        \note If present, must be dynamically allocated. */
    char *type_name;

    /** This stores information about array arity (dimension)
        and size for each dimension, e.g.,
        for array[1][2][3], arity equal to { 1, 2, 3 }.

        Represented as ast_compound of ast_int's. */
    struct ast_node *arity;

    /** `extern int a[];`, size of the first dimension is defined
        elsewhere, the one in `arity` is a placeholder. */
    bool unsized;

    enum ast_storage_class storage;
    /** `_Thread_local` or `__thread` object with static storage. */
    bool is_thread_local;

    /** Depth of pointer, like for
        int ***ptr[2] pointer depth = 3, for
        int *ptr[2] = 1, for
        int var[2] = 0. */
    uint16_t ptr_depth;

    /** Declaration body (expression after `=`).

        \note Must be initialized only if ptr_depth >= 1.
              1) int  mem[1]; <- OK
              2) int *mem[1] = &other_mem[0];
                              <- OK
              3) int *mem[1]; <- Error: pointer declaration
                              <-        points to nothing. */
    struct ast_node *body;
};

/** \note type_name may be NULL. */
wur struct ast_node *ast_array_decl_init(
    enum data_type   dt,
    char            *name,
    char            *type_name,
    struct ast_node *arity,
    uint16_t         ptr_depth,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_array_decl_cleanup(struct ast_array_decl *ast);


/**********************************************
 **              Binary expression           **
 **********************************************/
struct ast_binary {
    enum token_type  op;
    struct ast_node *lhs;
    struct ast_node *rhs;
};

wur struct ast_node *ast_binary_init(
    enum token_type  op,
    struct ast_node *lhs,
    struct ast_node *rhs,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_binary_cleanup(struct ast_binary *ast);


/**********************************************
 **              Boolean                     **
 **********************************************/
struct ast_bool {
    bool value;
};

wur
struct ast_node *ast_bool_init(bool value, uint32_t line_no, uint32_t col_no);
void             ast_bool_cleanup(struct ast_bool *ast);


/**********************************************
 **              Break statement             **
 **********************************************/
struct ast_break {
    /** Empty. */
};

wur
struct ast_node *ast_break_init(uint32_t line_no, uint32_t col_no);
void             ast_break_cleanup(struct ast_break *ast);


/**********************************************
 **         Goto statement and label         **
 **********************************************/
/** `goto label;` and `label:`. Statement after label is the
    next statement of compound. */
struct ast_goto {
    char *label; /** \note Must be dynamically allocated. */
};

wur
struct ast_node *ast_goto_init(char *label, uint32_t line_no, uint32_t col_no);
void             ast_goto_cleanup(struct ast_goto *ast);

struct ast_label {
    char *label; /** \note Must be dynamically allocated. */
};

wur
struct ast_node *ast_label_init(char *label, uint32_t line_no, uint32_t col_no);
void             ast_label_cleanup(struct ast_label *ast);


/**********************************************
 **              Case label                  **
 **********************************************/
struct ast_case {
    /** Value of `case` label.

        \note May be NULL. If so, this statement represents
              `default` label. Must be of type ast_int otherwise. */
    struct ast_node *value;
    /** Statements following the label up to the next label
        or the end of `switch` statement.

        \note Must be of type ast_compound. */
    struct ast_node *body;
};

wur struct ast_node *ast_case_init(
    struct ast_node *value,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_case_cleanup(struct ast_case *ast);


/**********************************************
 **              Character                   **
 **********************************************/
struct ast_char {
    char value;
};

wur
struct ast_node *ast_char_init(char value, uint32_t line_no, uint32_t col_no);
void             ast_char_cleanup(struct ast_char *ast);


/**********************************************
 **              Compound statement          **
 **********************************************/
struct ast_compound {
    uint64_t          size;
    struct ast_node **stmts;
    /** Comma operator: expressions are evaluated in order,
        value is the value of the last one. */
    bool              is_comma;
};

wur struct ast_node *ast_compound_init(
    uint64_t          size,
    struct ast_node **stmts,
    uint32_t          line_no,
    uint32_t          col_no
);
void ast_compound_cleanup(struct ast_compound *ast);


/**********************************************
 **           Conditional operator           **
 **********************************************/
struct ast_conditional {
    struct ast_node *cond;
    struct ast_node *lhs; /** Evaluated if condition is true. */
    struct ast_node *rhs; /** Evaluated otherwise. */
};

wur struct ast_node *ast_conditional_init(
    struct ast_node *cond,
    struct ast_node *lhs,
    struct ast_node *rhs,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_conditional_cleanup(struct ast_conditional *ast);


/**********************************************
 **              Continue statement          **
 **********************************************/
struct ast_continue {
    /** Empty. */
};

wur
struct ast_node *ast_continue_init(uint32_t line_no, uint32_t col_no);
void             ast_continue_cleanup(struct ast_continue *ast);


/**********************************************
 **              Do while                    **
 **********************************************/
struct ast_do_while {
    struct ast_node *body;
    struct ast_node *cond;
};

wur struct ast_node *ast_do_while_init(
    struct ast_node *body,
    struct ast_node *cond,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_do_while_cleanup(struct ast_do_while *ast);


/**********************************************
 **          Floating point literal          **
 **********************************************/
struct ast_float {
    double value;
};

wur
struct ast_node *ast_float_init(double value, uint32_t line_no, uint32_t col_no);
void             ast_float_cleanup(struct ast_float *ast);


/**********************************************
 **              For statement               **
 **********************************************/
struct ast_for {
    struct ast_node *init;      /** \note May be NULL. */
    struct ast_node *cond;      /** \note May be NULL. */
    struct ast_node *increment; /** \note May be NULL. */
    struct ast_node *body;
};

wur struct ast_node *ast_for_init(
    struct ast_node *init,
    struct ast_node *cond,
    struct ast_node *increment,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_for_cleanup(struct ast_for *ast);


/**********************************************
 **           Range for statement            **
 **********************************************/
struct ast_for_range {
    struct ast_node *iter; /** Variable or array declarator. */
    struct ast_node *range_target; /** Expression. */
    struct ast_node *body;
};

wur struct ast_node *ast_for_range_init(
    struct ast_node *iter,
    struct ast_node *range_target,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_for_range_cleanup(struct ast_for_range *ast);


/**********************************************
 **              Function call               **
 **********************************************/
struct ast_fn_call {
    char            *name; /** \note Must be dynamically allocated. */
    struct ast_node *args;
    /** Call through pointer to function: expression, which value
        is called, `name` is empty then. NULL for direct call. */
    struct ast_node *callee;
    /** Type of value returned by call through pointer. */
    enum data_type   ret_dt;
    uint16_t         ret_ptr_depth;
};

wur struct ast_node *ast_fn_call_init(
    char            *name,
    struct ast_node *args,
    uint32_t        line_no,
    uint32_t        col_no
);
void ast_fn_call_cleanup(struct ast_fn_call *ast);


/**********************************************
 **              Function declaration        **
 **********************************************/
struct ast_fn_decl {
    enum data_type   data_type;
    uint16_t         ptr_depth;
    char            *name; /** \note Must be dynamically allocated. */
    struct ast_node *args;
    struct ast_node *body; /** \note May be NULL. If so, this statement represents
                                     function prototype. */
    int              line_no;
    enum ast_storage_class storage;
    /** Parameter list ends with `...`. */
    bool             variadic;
    /** Declared `inline`, it is not reported as unused. */
    bool             is_inline;
    /** Declared with `__asm__` label of another name. */
    bool             is_asm_alias;
};

wur struct ast_node *ast_fn_decl_init(
    enum data_type   data_type,
    uint16_t         ptr_depth,
    char            *name,
    struct ast_node *args,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_fn_decl_cleanup(struct ast_fn_decl *ast);


/**********************************************
 **              If statement                **
 **********************************************/
struct ast_if {
    struct ast_node *cond;
    struct ast_node *body;
    struct ast_node *else_body; /** \note May be NULL. */
};

wur struct ast_node *ast_if_init(
    struct ast_node *cond,
    struct ast_node *body,
    struct ast_node *else_body,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_if_cleanup(struct ast_if *ast);


/**********************************************
 **              Structure access            **
 **********************************************/
struct ast_member {
    /** This represents left side of member operator.
        May represent struct ast_symbol, struct ast_unary and so on. */
    struct ast_node *structure;
    /** This represents right side of member operator.
        May represent struct ast_member and form nested operator. */
    struct ast_node *member;
};

wur struct ast_node *ast_member_init(
    struct ast_node *structure,
    struct ast_node *member,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_member_cleanup(struct ast_member *ast);


/**********************************************
 **              Integral literal            **
 **********************************************/
struct ast_int {
    /** Type of literal is `int`, wider literal is converted
        to its type with ast_implicit_cast. */
    int64_t value;
};

wur
struct ast_node *ast_int_init(int64_t value, uint32_t line_no, uint32_t col_no);
void             ast_int_cleanup(struct ast_int *ast);


/**********************************************
 **              Return statement            **
 **********************************************/
struct ast_ret {
    struct ast_node *op; /** \note May be NULL to represent
                                   return from void function. */
};

wur
struct ast_node *ast_ret_init(struct ast_node *op, uint32_t line_no, uint32_t col_no);
void             ast_ret_cleanup(struct ast_ret *ast);


/**********************************************
 **              String literal              **
 **********************************************/
struct ast_string {
    uint64_t  len;
    char     *value; /** \note Must be dynamically allocated. */
};

wur
struct ast_node *ast_string_init(
    uint64_t  len,
    char     *value,
    uint32_t  line_no,
    uint32_t  col_no
);
void ast_string_cleanup(struct ast_string *ast);


/**********************************************
 **          Structure declaration           **
 **********************************************/
struct ast_struct_decl {
    char            *name; /** \note Must be dynamically allocated. */
    struct ast_node *decls;
};

wur struct ast_node *ast_struct_decl_init(
    char            *name,
    struct ast_node *decls,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_struct_decl_cleanup(struct ast_struct_decl *ast);


/**********************************************
 **              Switch statement            **
 **********************************************/
struct ast_switch {
    struct ast_node *cond;
    /** Labels in order of appearance. Control falls
        through from one label body to the next one.

        \note Must be of type ast_compound of ast_case's. */
    struct ast_node *cases;
};

wur struct ast_node *ast_switch_init(
    struct ast_node *cond,
    struct ast_node *cases,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_switch_cleanup(struct ast_switch *ast);


/**********************************************
 **              Symbol                      **
 **********************************************/
struct ast_sym {
    char *value; /** \note Must be dynamically allocated. */
};

wur
struct ast_node *ast_sym_init(char *value, uint32_t line_no, uint32_t col_no);
void             ast_sym_cleanup(struct ast_sym *ast);


/**********************************************
 **              Unary statement             **
 **********************************************/
struct ast_unary {
    enum ast_type    type; /** Prefix or postfix. */
    enum token_type  op;
    struct ast_node *operand;
    /** Value added by ++ and --, which is size of pointed
        object for pointers. 1 by default. */
    int64_t          step;
};

wur struct ast_node *ast_unary_init(
    enum ast_type    type,
    enum token_type  op,
    struct ast_node *operand,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_unary_cleanup(struct ast_unary *ast);


/**********************************************
 **              Variable declaration        **
 **********************************************/
struct ast_var_decl {
    /** Data type of array. */
    enum data_type dt;

    /** Variable name.
       
        \note Must be dynamically allocated. */
    char *name;

    /** Optional type name for arrays of structure type.
       
        \note - If present, must be dynamically allocated.
              - May be NULL. If so, this statement represents
                primitive type declaration. */
    char *type_name;

    /** Depth of pointer, like for
        int ***ptr, ptr depth = 3, for
        int *ptr = 1, for
        int var = 0. */
    uint64_t ptr_depth;

    /** Declaration body (expression after `=`).
       
        \note May be NULL. If so, this statement represents declarator
              without initializer. */
    struct ast_node *body;

    enum ast_storage_class storage;
    /** `_Thread_local` or `__thread` object with static storage. */
    bool is_thread_local;
};

/** \note type_name may be NULL. */
wur struct ast_node *ast_var_decl_init(
    enum data_type    dt,
    char             *name,
    char             *type_name,
    uint16_t          ptr_depth,
    struct ast_node  *body,
    uint32_t          line_no,
    uint32_t          col_no
);
void ast_var_decl_cleanup(struct ast_var_decl *ast);


/**********************************************
 **              While statement             **
 **********************************************/
struct ast_while {
    struct ast_node *cond;
    struct ast_node *body;
};

wur struct ast_node *ast_while_init(
    struct ast_node *cond,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_while_cleanup(struct ast_while *ast);


/**********************************************
 **              Implicit cast               **
 **********************************************/
struct ast_implicit_cast {
    enum data_type   to;
    struct ast_node *body;
    /** Pointer type, like (struct s **) or (void *). Set after
        initialization, 0 by default. */
    uint16_t         ptr_depth;
    /** Structure name of pointer to structure.

        \note If present, must be dynamically allocated. */
    char            *type_name;
};

wur struct ast_node *ast_implicit_cast_init(
    enum data_type   to,
    struct ast_node *body,
    uint32_t         line_no,
    uint32_t         col_no
);
void ast_implicit_cast_cleanup(struct ast_implicit_cast *ast);

#endif // WEAK_COMPILER_FRONTEND_AST_H
