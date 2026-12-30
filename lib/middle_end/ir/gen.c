/* gen.c - IR generator.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/gen.h"
#include "front_end/ast/ast.h"
#include "front_end/ast/ast_dump.h"
#include "front_end/ast/ast_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/storage.h"
#include "middle_end/ir/type.h"
#include "util/crc32.h"
#include "util/diagnostic.h"
#include "util/hashmap.h"
#include "util/unreachable.h"
#include "util/vector.h"
#include "util/sym_attr.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

/* Total list of functions. */
static ir_vector_t        ir_fn_decls;
/* Functions, which are declared only. */
static ir_vector_t        ir_fn_protos;
static struct ir_node    *ir_first;
static struct ir_node    *ir_last;
static struct ir_node    *ir_prev;
/* Our IR is designed to store a lot of implicit information
   and our language is not simply stack-based, when we can
   pop last two generated instructions and always know their
   type.
   So there is a type of last created instruction (if any),
   and mapping between symbol index and type. */
static enum data_type     ir_last_type;
static struct type       *ir_type_map;
static uint64_t           ir_type_map_size;
static uint64_t           ir_type_map_occupied;
/* Used to count alloca instructions.
   Conditions:
   - reset_state at the start of each function declaration,
   - increments with every created alloca instruction. */
static uint64_t           ir_var_idx;
static bool               ir_save_first;
static bool               ir_meta_is_loop;
/* Depth of source-level blocks ({ ... }). */
static uint64_t           ir_block_depth;
/* Loop index in function boundaries. If loop is nested,
   index is incremented sequentially. */
static uint64_t           ir_loop_idx;
static uint64_t           ir_meta_loop_idx;
/* This used to judge if we should put function call to IR list
   or use it as instruction operand. */
static bool               ir_is_global_scope;
static hashmap_t          ir_fn_return_types;
/* Variadic functions: name -> number of named parameters + 1. */
static hashmap_t          ir_fn_variadic;
/* Jumps of `break` and `continue` statements, whose targets are
   not known yet:

     - break   , jumps to the first statement after its loop;
     - continue, jumps to what follows the body of its loop: the
                 increment of `for`, the condition of `while` and
                 `do-while`.

   A loop remembers how many jumps there were when it began. The
   jumps above this mark belong to it (those of nested loops are
   resolved and removed when these loops end), see
   resolve_loop_jumps(). */
static ir_vector_t        ir_break_stack;
/* Labels of current function and jumps to them, which are
   resolved after the function body. Names belong to AST. */
struct ir_gen_label {
    const char     *name;
    uint64_t        idx;
    struct ir_node *jmp;
};
static vector_t(struct ir_gen_label) ir_labels;
static vector_t(struct ir_gen_label) ir_gotos;
static ir_vector_t        ir_continue_stack;
/* Source line of the AST node being visited. */
static uint32_t           ir_line_no;
/* Set when value of the expression being visited is not
   used, as in expression statement `i++;`. */
static bool               ir_value_discarded;
/* Inside of function definition, declarations of file
   scope define objects with static storage. */
static bool               ir_in_fn;
/* Function body is visited, not its arguments. */
static bool               ir_in_body;
/* Name of function being generated, for static locals. */
static const char        *ir_fn_name;

/* Object with static storage, visible by name. */
struct ir_gen_global {
    char           *sym;
    enum data_type  dt;
    uint64_t        ptr_depth;
    bool            is_array;
};

static vector_t(struct ir_global *)      ir_globals;
static vector_t(struct ir_gen_global *)  ir_global_names;
/* Counter of names of string literals and static locals. */
static uint64_t                          ir_static_idx;

/* Type of variable. Map grows for functions with many variables,
   returned pointer is valid until the next call. */
static struct type *ir_type_at(uint64_t idx)
{
    if (idx >= ir_type_map_size) {
        uint64_t size = ir_type_map_size ? ir_type_map_size : 1024;
        while (size <= idx)
            size *= 2;
        ir_type_map = weak_realloc(ir_type_map, size * sizeof (struct type));
        memset(ir_type_map + ir_type_map_size, 0, (size - ir_type_map_size) * sizeof (struct type));
        ir_type_map_size = size;
    }
    return &ir_type_map[idx];
}

static void ir_type_map_update_max(uint64_t max)
{
    ir_type_map_occupied = ir_type_map_occupied < max
                         ? max
                         : ir_type_map_occupied;
}

static void store_return_type(const char *name, enum data_type dt, uint64_t ptr_depth)
{
    hashmap_put(&ir_fn_return_types, crc32_string(name), (uint64_t) dt | (ptr_depth << 16));
}

static uint64_t load_return_ptr_depth(const char *name)
{
    bool ok = 0;
    uint64_t got = hashmap_get(&ir_fn_return_types, crc32_string(name), &ok);
    return ok ? got >> 16 : 0;
}

static enum data_type load_return_type(const char *name)
{
    bool ok = 0;
    uint64_t name_hash = crc32_string(name);
    uint64_t got = hashmap_get(&ir_fn_return_types, name_hash, &ok);
    if (!ok) {
        weak_unreachable("Cannot get return type for function `%s`", name);
    }

    return (enum data_type) (got & 0xFFFF);
}

static void try_add_meta(struct ir_node *ir)
{
    ir->meta.kind = IR_META_SYM;
    ir->meta.block_depth = ir_block_depth;
    ir->meta.global_loop_idx = ir_loop_idx;

    if (ir_meta_is_loop) {
        ir->meta.sym.loop = 1;
        ir->meta.sym.loop_idx = ir_meta_loop_idx++;
    }
}

/* Note: This function does not set previous pointers
         in IR list. Back edges always represents control flow
         and set up in `link()`. */
static void insert(struct ir_node *new_node)
{
    __weak_debug({
        __weak_debug_msg("Insert IR (instr_idx: %lu) :", new_node->instr_idx);
        ir_dump_node(stdout, new_node);
        puts("");
    });

    new_node->line_no = ir_line_no;
    try_add_meta(new_node);

    if (ir_save_first) {
        ir_first = new_node;
        ir_save_first = 0;
    }
    ir_last = new_node;

    if (ir_prev == NULL) {
        ir_prev = new_node;
        return;
    }

    ir_prev->next = new_node;
    new_node->prev = ir_prev;
    ir_prev = new_node;
}

really_inline static void insert_last()
{
    insert(ir_last);
}

/* visit() leaves an operand in `ir_last`. visit_expr() may leave
   there an expression, which is not stored to a temporary yet, so
   the consumer can use it directly. Then `ir_pending` is set, and
   the type is the one of the temporary it would be stored to. */
static bool                              ir_pending;
static enum data_type                    ir_pending_dt;
static uint64_t                          ir_pending_ptr_depth;
static enum data_type                    ir_fn_ret_dt;
static uint64_t                          ir_fn_ret_ptr;

static void visit(struct ast_node *ast);
static void visit_expr(struct ast_node *ast);

static void ir_set_pending(struct ir_node *value, enum data_type dt, uint64_t ptr_depth)
{
    ir_last              = value;
    ir_pending           = 1;
    ir_pending_dt        = dt;
    ir_pending_ptr_depth = ptr_depth;
}

static void ir_materialize_last()
{
    if (!ir_pending) {
        return;
    }

    ir_pending = 0;

    struct ir_node *value = ir_last;
    uint64_t        idx   = ir_var_idx++;
    struct ir_node *tmp   = ir_alloca_init(ir_pending_dt, ir_pending_ptr_depth, idx);

    ir_type_at(idx)->dt = ir_pending_dt;
    ir_type_at(idx)->ptr_depth = ir_pending_ptr_depth;
    ir_type_map_update_max(idx);

    /* Call is numbered when created and shares the number with
       its store, so the alloca, placed before, takes it over. */
    if (value->type == IR_FN_CALL) {
        uint64_t n       = value->instr_idx;
        value->instr_idx = tmp->instr_idx;
        tmp->instr_idx   = n;
    }

    insert(tmp);
    ir_last = ir_store_sym_init(idx, value);
    insert_last();
    ir_last = ir_sym_init(idx);
}

/* Store value in `ir_last` to variable. Expression of other type
   goes through temporary, as the store would convert it. */
static void store_to_var(uint64_t idx)
{
    /* Floating point value stored to floating point variable is
       converted by the store. */
    bool fp = ir_pending_ptr_depth == 0 && ir_type_at(idx)->ptr_depth == 0 &&
              data_type_is_float(ir_pending_dt) && data_type_is_float(ir_type_at(idx)->dt);

    if (ir_pending && !fp && (ir_pending_dt  != ir_type_at(idx)->dt ||
                       ir_pending_ptr_depth != ir_type_at(idx)->ptr_depth ||
                      (ir_pending_dt  == D_T_STRUCT && ir_pending_ptr_depth == 0))) {
        ir_materialize_last();
    }

    ir_pending = 0;
    ir_last = ir_store_sym_init(idx, ir_last);
    insert_last();
}

static void reset_fn_state()
{
    ir_storage_init();

    if (ir_type_map)
        memset(ir_type_map, 0, sizeof (struct type) * (ir_type_map_occupied + 1));
    ir_type_map_occupied = 0;

    ir_last_type = D_T_UNKNOWN;
    ir_var_idx = 0;
    ir_loop_idx = 0;
    ir_block_depth = 0;
    ir_first = NULL;
    ir_last = NULL;
    ir_prev = NULL;
    ir_save_first = 1;
    vector_free(ir_break_stack);
    vector_free(ir_continue_stack);
    vector_free(ir_labels);
    vector_free(ir_gotos);
}

static void reset_state()
{
    reset_fn_state();

    vector_free(ir_fn_decls);
    vector_free(ir_fn_protos);
    vector_foreach(ir_global_names, i) {
        weak_free(vector_at(ir_global_names, i)->sym);
        weak_free(vector_at(ir_global_names, i));
    }
    vector_free(ir_global_names);
    /* Ownership of objects is passed to the unit. */
    vector_foreach(ir_globals, i)
        weak_free(vector_at(ir_globals, i));
    vector_free(ir_globals);
    ir_static_idx = 0;
    ir_in_fn = 0;
    if (ir_fn_return_types.buckets) {
        hashmap_destroy(&ir_fn_return_types);
    }
    if (ir_fn_variadic.buckets) {
        hashmap_destroy(&ir_fn_variadic);
    }

    hashmap_init(&ir_fn_return_types, 32);
    hashmap_init(&ir_fn_variadic, 32);
    ir_line_no = 0;
}

/* Expression, whose value is not used. */
static void visit_discarded(struct ast_node *ast)
{
    ir_value_discarded = 1;
    visit(ast);
    ir_value_discarded = 0;
}

/* Primitives. They are not pushed to ir_stmts, because
   they are immediate values. */

static void visit_bool(struct ast_bool *ast)
{
    ir_last = ir_imm_bool_init(ast->value);
    ir_last_type = D_T_BOOL;
}

static void visit_char(struct ast_char *ast)
{
    ir_last = ir_imm_char_init(ast->value);
    ir_last_type = D_T_CHAR;
}

static void visit_float(struct ast_float *ast)
{
    ir_last = ir_imm_float_init(ast->value);
    ir_last_type = D_T_DOUBLE;
}

static void visit_int(struct ast_int *ast)
{
    /* Literal of wider type is converted by visit_cast(). */
    if (ast->value >= INT32_MIN && ast->value <= INT32_MAX) {
        ir_last = ir_imm_int_init(ast->value);
        ir_last_type = D_T_INT;
    } else {
        ir_last = ir_imm_long_init(ast->value);
        ir_last_type = D_T_LONG;
    }
}

/**********************************************
 **      Objects with static storage         **
 **********************************************/
static struct ir_gen_global *global_lookup(const char *name)
{
    vector_foreach_back(ir_global_names, i) {
        if (!strcmp(vector_at(ir_global_names, i)->sym, name)) {
            return vector_at(ir_global_names, i);
        }
    }
    return NULL;
}

static struct ir_global *global_object(const char *sym)
{
    vector_foreach(ir_globals, i) {
        if (!strcmp(vector_at(ir_globals, i)->name, sym)) {
            return vector_at(ir_globals, i);
        }
    }
    return NULL;
}

/* Name visible in current scope: local variable or object
   with static storage. */
struct ir_gen_name {
    struct ir_storage_record *local;
    struct ir_gen_global      global;
};

static bool name_lookup(const char *name, struct ir_gen_name *out)
{
    struct ir_storage_record *rec = ir_in_fn ? ir_storage_get(name) : NULL;

    memset(out, 0, sizeof (*out));

    if (rec && !rec->global) {
        out->local = rec;
        return 1;
    }

    if (rec) {
        out->global.sym       = (char *) rec->global;
        out->global.dt        = rec->dt;
        out->global.ptr_depth = rec->ptr_depth;
        out->global.is_array  = rec->is_array;
        return 1;
    }

    struct ir_gen_global *g = global_lookup(name);
    if (!g) {
        return 0;
    }

    out->global = *g;
    return 1;
}

/* Temporary with address of object: `t = &sym`. For array
   it is a pointer to the first element. */
static uint64_t emit_global_addr(struct ir_gen_global *g)
{
    uint64_t idx = ir_var_idx++;

    ir_last = ir_alloca_init(g->dt, g->ptr_depth + 1, idx);
    ir_type_at(idx)->dt = g->dt;
    ir_type_at(idx)->ptr_depth = g->ptr_depth + 1;
    ir_type_map_update_max(idx);
    insert_last();

    ir_last = ir_store_sym_init(idx, ir_addr_init(strdup(g->sym)));
    insert_last();

    return idx;
}

static uint64_t global_elem_size(enum data_type dt, uint64_t ptr_depth)
{
    if (ptr_depth > 0) {
        return 8;
    }
    if (dt == D_T_STRUCT || dt == D_T_VOID) {
        weak_unreachable("Unsupported type of object with static storage");
    }
    return data_type_size[dt];
}

static struct ir_global *global_new(const char *sym)
{
    struct ir_global *g = weak_calloc(1, sizeof (struct ir_global));
    g->name  = strdup(sym);
    g->align = 1;
    vector_push_back(ir_globals, g);
    return g;
}

static void global_add_reloc(struct ir_global *g, uint64_t off, const char *sym, int64_t addend)
{
    g->relocs = weak_realloc(g->relocs, (g->relocs_count + 1) * sizeof (struct ir_global_reloc));
    g->relocs[g->relocs_count++] = (struct ir_global_reloc) {
        .off    = off,
        .sym    = strdup(sym),
        .addend = addend
    };
}

/* String literal is read-only array of static storage. */
static char *global_string(const char *value, uint64_t len)
{
    char name[64];
    snprintf(name, sizeof (name), ".L.str.%lu", ir_static_idx++);

    struct ir_global *g = global_new(name);
    g->size      = len + 1;
    g->data      = weak_calloc(1, len + 1);
    g->is_static = 1;
    g->is_const  = 1;
    memcpy(g->data, value, len);

    return g->name;
}

static bool const_int(struct ast_node *ast, int64_t *out);

static bool const_float(struct ast_node *ast, double *out)
{
    int64_t i = 0;

    switch (ast->type) {
    case AST_FLOAT: {
        struct ast_float *f = ast->ast;
        *out = f->value;
        return 1;
    }
    case AST_IMPLICIT_CAST: {
        struct ast_implicit_cast *cast = ast->ast;
        if (!data_type_is_float(cast->to)) {
            if (!const_int(ast, &i)) {
                return 0;
            }
            *out = data_type_is_unsigned(cast->to) ? (double) (uint64_t) i : (double) i;
            return 1;
        }
        if (!const_float(cast->body, out)) {
            return 0;
        }
        if (cast->to == D_T_FLOAT) {
            *out = (float) *out;
        }
        return 1;
    }
    case AST_FUNCTION_CALL: {
        /* INFINITY and NAN, see __fcc_special() of prelude. */
        struct ast_fn_call  *call = ast->ast;
        struct ast_compound *args = call->args ? call->args->ast : NULL;
        if (call->callee || strcmp(call->name, "__fcc_special") ||
            !args || args->size != 1 || !const_int(args->stmts[0], &i)) {
            return 0;
        }
        *out = i ? __builtin_nan("") : __builtin_inf();
        return 1;
    }
    case AST_CONDITIONAL: {
        struct ast_conditional *c = ast->ast;
        double                  v = 0;
        if (!const_float(c->cond, &v)) {
            return 0;
        }
        return const_float(v != 0 ? c->lhs : c->rhs, out);
    }
    case AST_BINARY: {
        struct ast_binary *b = ast->ast;
        double             l = 0;
        double             r = 0;
        /* Integer operation, e.g. 1 / 2 inside of float expression. */
        if (const_int(ast, &i)) {
            *out = (double) i;
            return 1;
        }
        if (!const_float(b->lhs, &l) || !const_float(b->rhs, &r)) {
            return 0;
        }
        switch (b->op) {
        case TOK_PLUS:  *out = l + r; return 1;
        case TOK_MINUS: *out = l - r; return 1;
        case TOK_STAR:  *out = l * r; return 1;
        case TOK_SLASH: *out = l / r; return 1;
        default:        return 0;
        }
    }
    case AST_PREFIX_UNARY: {
        struct ast_unary *u = ast->ast;
        if (u->op != TOK_MINUS || !const_float(u->operand, out)) {
            return 0;
        }
        *out = -*out;
        return 1;
    }
    default:
        if (!const_int(ast, &i)) {
            return 0;
        }
        *out = (double) i;
        return 1;
    }
}

/* Integer constant expression. Value is truncated to target
   type of conversions. */
static bool const_int(struct ast_node *ast, int64_t *out)
{
    int64_t l = 0;
    int64_t r = 0;
    double  f = 0;

    switch (ast->type) {
    case AST_INT:   *out = ((struct ast_int *)  ast->ast)->value; return 1;
    case AST_CHAR:  *out = ((struct ast_char *) ast->ast)->value; return 1;
    case AST_BOOL:  *out = ((struct ast_bool *) ast->ast)->value; return 1;
    case AST_IMPLICIT_CAST: {
        struct ast_implicit_cast *cast = ast->ast;
        if (data_type_is_float(cast->to)) {
            return 0;
        }
        if (!const_int(cast->body, &l)) {
            if (!const_float(cast->body, &f)) {
                return 0;
            }
            l = cast->to == D_T_BOOL ? f != 0 : (int64_t) f;
        }
        if (cast->to == D_T_BOOL) {
            *out = l != 0;
            return 1;
        }
        int bits = data_type_size[cast->to] * 8;
        if (bits > 0 && bits < 64) {
            uint64_t mask = (1ULL << bits) - 1;
            uint64_t v    = (uint64_t) l & mask;
            if (!data_type_is_unsigned(cast->to) && (v >> (bits - 1))) {
                v |= ~mask;
            }
            l = (int64_t) v;
        }
        *out = l;
        return 1;
    }
    case AST_PREFIX_UNARY: {
        struct ast_unary *u = ast->ast;
        if (!const_int(u->operand, &l)) {
            return 0;
        }
        switch (u->op) {
        case TOK_MINUS: *out = -l; return 1;
        case TOK_TILDE: *out = ~l; return 1;
        case TOK_NOT:   *out = !l; return 1;
        default:        return 0;
        }
    }
    case AST_CONDITIONAL: {
        struct ast_conditional *c = ast->ast;
        if (!const_int(c->cond, &l)) {
            return 0;
        }
        return const_int(l ? c->lhs : c->rhs, out);
    }
    case AST_BINARY: {
        struct ast_binary *b = ast->ast;
        if (!const_int(b->lhs, &l) || !const_int(b->rhs, &r)) {
            return 0;
        }
        switch (b->op) {
        case TOK_PLUS:    *out = l + r;  return 1;
        case TOK_MINUS:   *out = l - r;  return 1;
        case TOK_STAR:    *out = l * r;  return 1;
        case TOK_SLASH:   if (!r) { return 0; } *out = l / r; return 1;
        case TOK_MOD:     if (!r) { return 0; } *out = l % r; return 1;
        case TOK_SHL:     *out = l << r; return 1;
        case TOK_SHR:     *out = l >> r; return 1;
        case TOK_BIT_AND: *out = l & r;  return 1;
        case TOK_BIT_OR:  *out = l | r;  return 1;
        case TOK_XOR:     *out = l ^ r;  return 1;
        case TOK_LT:      *out = l < r;  return 1;
        case TOK_GT:      *out = l > r;  return 1;
        case TOK_LE:      *out = l <= r; return 1;
        case TOK_GE:      *out = l >= r; return 1;
        case TOK_EQ:      *out = l == r; return 1;
        case TOK_NEQ:     *out = l != r; return 1;
        case TOK_AND:     *out = l && r; return 1;
        case TOK_OR:      *out = l || r; return 1;
        default:          return 0;
        }
    }
    default:
        return 0;
    }
}

/* Address constant: string literal, &object, &array[const],
   array or function name. */
static bool const_addr(struct ast_node *ast, const char **sym, int64_t *addend)
{
    struct ir_gen_name name = {0};

    *addend = 0;

    switch (ast->type) {
    case AST_IMPLICIT_CAST: {
        struct ast_implicit_cast *cast = ast->ast;
        return const_addr(cast->body, sym, addend);
    }
    case AST_BINARY: {
        /* Address plus or minus constant, which is offset in bytes
           after lowering of pointer arithmetic: (char *) a + 8. */
        struct ast_binary *bin = ast->ast;
        int64_t            off = 0;
        if (bin->op != TOK_PLUS && bin->op != TOK_MINUS) {
            return 0;
        }
        if (!const_int(bin->rhs, &off) || !const_addr(bin->lhs, sym, addend)) {
            return 0;
        }
        *addend += bin->op == TOK_PLUS ? off : -off;
        return 1;
    }
    case AST_CONDITIONAL: {
        struct ast_conditional *c    = ast->ast;
        int64_t                 cond = 0;
        return const_int(c->cond, &cond) && const_addr(cond ? c->lhs : c->rhs, sym, addend);
    }
    case AST_STRING: {
        struct ast_string *s = ast->ast;
        *sym = global_string(s->value, s->len);
        return 1;
    }
    case AST_SYMBOL: {
        const char *n = ((struct ast_sym *) ast->ast)->value;
        if (name_lookup(n, &name) && !name.local && name.global.is_array) {
            *sym = name.global.sym;
            return 1;
        }
        /* Function. */
        if (!name_lookup(n, &name)) {
            *sym = n;
            return 1;
        }
        return 0;
    }
    case AST_PREFIX_UNARY: {
        struct ast_unary *u = ast->ast;
        if (u->op != TOK_BIT_AND) {
            return 0;
        }
        if (u->operand->type == AST_SYMBOL) {
            const char *n = ((struct ast_sym *) u->operand->ast)->value;
            if (!name_lookup(n, &name)) {
                *sym = n;
                return 1;
            }
            if (name.local) {
                return 0;
            }
            *sym = name.global.sym;
            return 1;
        }
        if (u->operand->type == AST_ARRAY_ACCESS) {
            struct ast_array_access *a   = u->operand->ast;
            struct ast_compound     *idx = a->indices->ast;
            int64_t                  i   = 0;
            if (idx->size != 1 || !const_int(idx->stmts[0], &i)) {
                return 0;
            }
            if (!name_lookup(a->name, &name) || name.local || !name.global.is_array) {
                return 0;
            }
            *sym    = name.global.sym;
            *addend = i * (int64_t) global_elem_size(name.global.dt, name.global.ptr_depth);
            return 1;
        }
        return 0;
    }
    default:
        return 0;
    }
}

/* Value of static initializer at `off` of object data. */
static void global_init_elem(
    struct ir_global *g,
    uint64_t          off,
    struct ast_node  *ast,
    enum data_type    dt,
    uint64_t          ptr_depth
) {
    uint64_t    size   = global_elem_size(dt, ptr_depth);
    int64_t     i      = 0;
    double      f      = 0;
    const char *sym    = NULL;
    int64_t     addend = 0;

    if (ptr_depth > 0 && const_addr(ast, &sym, &addend)) {
        global_add_reloc(g, off, sym, addend);
        return;
    }

    if (data_type_is_float(dt) && ptr_depth == 0) {
        if (!const_float(ast, &f)) {
            weak_compile_error(ast->line_no, ast->col_no, "Initializer element is not constant");
        }
        if (dt == D_T_DOUBLE) {
            memcpy(g->data + off, &f, sizeof (f));
        } else {
            float v = (float) f;
            memcpy(g->data + off, &v, sizeof (v));
        }
        return;
    }

    if (!const_int(ast, &i)) {
        if (!const_float(ast, &f)) {
            weak_compile_error(ast->line_no, ast->col_no, "Initializer element is not constant");
        }
        i = (int64_t) f;
    }

    /* Little-endian. */
    for (uint64_t b = 0; b < size; ++b) {
        g->data[off + b] = (uint8_t) ((uint64_t) i >> (b * 8));
    }
}

/* Attributes of static local, which is being visited. */
static const struct sym_attr *ir_local_attr;

/* Object with static storage: file scope object, static
   local or extern declaration. */
static void define_global(
    const char             *name,
    enum ast_storage_class  storage,
    bool                    is_tls,
    enum data_type          dt,
    uint64_t                ptr_depth,
    struct ast_node        *arity,
    struct ast_node        *body
) {
    bool     is_array = arity != NULL;
    uint64_t elems    = 1;
    char     sym[512];

    if (is_array) {
        struct ast_compound *dims = arity->ast;
        for (uint64_t i = 0; i < dims->size; ++i) {
            elems *= ((struct ast_int *) dims->stmts[i]->ast)->value;
        }
    }

    /* Static local has unique name in the unit. */
    if (ir_in_fn && storage == AST_STORAGE_STATIC) {
        snprintf(sym, sizeof (sym), "%s.%s.%lu", ir_fn_name, name, ir_static_idx++);
    } else {
        snprintf(sym, sizeof (sym), "%s", name);
    }

    if (ir_in_fn) {
        ir_storage_push_global(name, NULL, dt, ptr_depth, is_array);
    } else if (!global_lookup(sym)) {
        struct ir_gen_global *g = weak_calloc(1, sizeof (struct ir_gen_global));
        g->sym = strdup(sym);
        g->dt = dt;
        g->ptr_depth = ptr_depth;
        g->is_array = is_array;
        vector_push_back(ir_global_names, g);
    }

    struct ir_global *g = global_object(sym);

    if (ir_in_fn) {
        /* Name of the object outlives the storage record. */
        struct ir_storage_record *rec = ir_storage_get(name);
        rec->global = g ? g->name : NULL;
    }

    if (storage == AST_STORAGE_EXTERN) {
        if (!g) {
            g = global_new(sym);
            g->is_extern = 1;
        }
        g->is_tls |= is_tls;
    } else {
        /* Definition after declaration. */
        if (!g) {
            g = global_new(sym);
        } else if (g->is_extern) {
            g->is_extern = 0;
        } else if (g->size > 0 && body) {
            weak_unreachable("Redefinition of `%s`", sym);
        }

        uint64_t elem = global_elem_size(dt, ptr_depth);

        g->is_static = storage == AST_STORAGE_STATIC;
        g->is_tls   |= is_tls;
        g->size      = elems * elem;
        /* Structure is array of bytes, it is aligned as any
           object of its size can be. */
        g->align     = g->size >= 8 ? 8 : (elem > 8 ? 8 : elem);

        if (ir_in_fn && storage == AST_STORAGE_STATIC && ir_local_attr) {
            sym_attr_put(sym, ir_local_attr);
        }
        /* Object in named section is a part of table, which other
           units add elements to, so it has exact alignment. */
        const struct sym_attr *attr = sym_attr_get(sym);
        if (attr && attr->section[0] && attr->type_align > 0) {
            g->align = attr->type_align;
        }
        if (attr && attr->align > g->align) {
            g->align = attr->align;
        }

        if (body && !g->data) {
            g->data = weak_calloc(1, g->size);
            struct ast_compound *values = body->type == AST_COMPOUND_STMT ? body->ast : NULL;
            /* Entries `offset = (type) value` of aggregate, see
               make_static_entries() of parser. */
            bool entries = values && (values->size == 0 || (
                values->stmts[0]->type == AST_BINARY &&
                ((struct ast_binary *) values->stmts[0]->ast)->lhs->type == AST_INT &&
                ((struct ast_binary *) values->stmts[0]->ast)->rhs->type == AST_IMPLICIT_CAST));
            if (entries) {
                for (uint64_t i = 0; i < values->size; ++i) {
                    struct ast_binary        *e    = values->stmts[i]->ast;
                    struct ast_implicit_cast *cast = e->rhs->ast;
                    uint64_t                  off  = ((struct ast_int *) e->lhs->ast)->value;
                    global_init_elem(g, off, e->rhs, cast->to, cast->ptr_depth);
                }
            } else if (is_array) {
                struct ast_compound *values = body->ast;
                for (uint64_t i = 0; i < values->size && i < elems; ++i) {
                    global_init_elem(g, i * elem, values->stmts[i], dt, ptr_depth);
                }
            } else {
                global_init_elem(g, 0, body, dt, ptr_depth);
            }
        }
    }

    if (ir_in_fn) {
        ir_storage_get(name)->global = g->name;
    }
}

static void visit_string(struct ast_string *ast)
{
    struct ir_gen_global g = {
        .sym       = global_string(ast->value, ast->len),
        .dt        = D_T_CHAR,
        .ptr_depth = 0,
        .is_array  = 1
    };

    ir_set_pending(ir_addr_init(strdup(g.sym)), D_T_CHAR, /*ptr_depth=*/1);
    ir_last_type = D_T_CHAR;
}

/* Value of object with static storage. Array is converted
   to pointer to its first element. */
static void visit_global_sym(struct ir_gen_global *g)
{
    if (g->is_array) {
        ir_set_pending(ir_addr_init(strdup(g->sym)), g->dt, g->ptr_depth + 1);
    } else {
        ir_last = ir_sym_ptr_init(emit_global_addr(g));
    }
    ir_last_type = g->dt;
}

/* Pointer depth of value of IR operand. */
static uint64_t value_ptr_depth(struct ir_node *node)
{
    if (!node || node->type != IR_SYM) {
        return 0;
    }

    struct ir_sym *sym = node->ir;
    uint64_t       pd  = ir_type_at(sym->idx)->ptr_depth;

    if (sym->addr_of) {
        return pd + 1;
    }
    if (sym->deref) {
        return pd > 0 ? pd - 1 : 0;
    }
    return pd;
}

/* Integer value of type `dt` narrower than 8 bytes. */
static int32_t int_truncate(int64_t v, enum data_type dt)
{
    switch (dt) {
    case D_T_CHAR:   return (int8_t)   v;
    case D_T_UCHAR:  return (uint8_t)  v;
    case D_T_SHORT:  return (int16_t)  v;
    case D_T_USHORT: return (uint16_t) v;
    default:         return (int32_t)  v;
    }
}

static double imm_as_double(struct ir_imm *imm)
{
    switch (imm->type) {
    case IMM_BOOL:  return (double) imm->imm.__bool;
    case IMM_CHAR:  return (double) imm->imm.__char;
    case IMM_INT:   return (double) imm->imm.__int;
    case IMM_LONG:  return (double) imm->imm.__long;
    case IMM_FLOAT: return imm->imm.__float;
    default:
        weak_unreachable("Unknown immediate type (numeric: %d)", imm->type);
    }
}

/* Immediate converted to or from floating point type `to`. */
static struct ir_node *imm_convert(struct ir_node *node, enum data_type to)
{
    struct ir_imm *imm = node->ir;
    double         v   = imm_as_double(imm);
    struct ir_node *res = NULL;

    if (data_type_is_float(to)) {
        res = ir_imm_float_init(to == D_T_FLOAT ? (double) (float) v : v);
    } else if (imm->type != IMM_FLOAT) {
        return node;
    } else if (to == D_T_BOOL) {
        res = ir_imm_bool_init(v != 0.0);
    } else if (data_type_size[to] == 8) {
        res = ir_imm_long_init(to == D_T_ULONG ? (int64_t) (uint64_t) v : (int64_t) v);
    } else {
        int64_t i = data_type_is_unsigned(to) ? (int64_t) (uint64_t) v : (int64_t) v;
        res = ir_imm_int_init((uint64_t) int_truncate(i, to));
    }
    ir_node_cleanup(node);
    return res;
}

static void visit_cast(struct ast_implicit_cast *ast)
{
    visit(ast->body);

    enum data_type from     = ir_last_type;
    uint64_t       from_ptr = value_ptr_depth(ir_last);

    /* Conversion from or to integer type other than `char`
       and `int` is done by store to variable of target type,
       which extends, truncates or converts the value. Pointer
       is stored, so further loads use the new pointed type. */
    bool pointer = ast->ptr_depth > 0 || from_ptr > 0;
    /* `int` converted to `char` is truncated. */
    bool narrow  = from == D_T_INT && ast->to == D_T_CHAR && ir_last->type != IR_IMM;
    /* Integer converted to floating point or back. Floating
       point registers hold binary64, so `float` to `double`
       needs no conversion, except for call arguments (see
       visit_fn_call()). */
    bool widen   = from == D_T_FLOAT && ast->to == D_T_DOUBLE;
    bool fconv   = from != ast->to && (data_type_is_float(from) || data_type_is_float(ast->to)) &&
                   !widen && ir_last->type != IR_IMM;

    /* Constant is converted right away. */
    if (!pointer && ir_last->type == IR_IMM && (data_type_is_float(from) || data_type_is_float(ast->to))) {
        ir_last = imm_convert(ir_last, ast->to);
        ir_last_type = ast->to;
        return;
    }

    if (pointer || narrow || fconv || (from != ast->to && (data_type_is_extended(from) || data_type_is_extended(ast->to)))) {
        ir_set_pending(ir_last, ast->to, ast->ptr_depth);
    }

    /* Result of conversion, like `int + (int) char`,
       has target type. */
    ir_last_type = ast->to;
}

/* Variable once again, for example to use value
   of assignment `a = (b = c)`. */
static struct ir_node *sym_reload(struct ir_node *node)
{
    struct ir_sym  *sym  = node->ir;
    struct ir_node *copy = ir_sym_init(sym->idx);
    struct ir_sym  *new  = copy->ir;

    new->deref     = sym->deref;
    new->addr_of   = sym->addr_of;
    new->type_info = sym->type_info;
    return copy;
}

/* Value stored to `float` object is rounded by the store, so
   conversion to `float` needs no variable of its own. */
static struct ast_node *stored_value(struct ast_node *rhs, enum data_type to, uint64_t to_ptr)
{
    if (to == D_T_FLOAT && to_ptr == 0 && rhs->type == AST_IMPLICIT_CAST) {
        struct ast_implicit_cast *cast = rhs->ast;
        if (cast->to == D_T_FLOAT && cast->ptr_depth == 0) {
            return cast->body;
        }
    }
    return rhs;
}

static void emit_assign(struct ast_binary *ast)
{
    visit(ast->lhs);
    struct ir_node *lhs = ir_last;
    struct ir_sym  *dst = lhs->ir;
    visit_expr(stored_value(ast->rhs, ir_type_at(dst->idx)->dt, value_ptr_depth(lhs)));

    struct ir_sym *to = lhs->ir;
    if (!to->deref && !to->addr_of) {
        store_to_var(to->idx);
    } else {
        ir_materialize_last();
        ir_last = ir_store_init(lhs, ir_last);
        insert_last();
    }
    /* Value of assignment is the assigned variable. */
    ir_last = sym_reload(lhs);
}

static bool comparison(enum token_type t)
{
    switch (t) {
    case TOK_EQ:
    case TOK_NEQ:
    case TOK_LE:
    case TOK_GE:
    case TOK_LT:
    case TOK_GT:
        return 1;
    default:
        return 0;
    }
}

/* Operations which can be placed into IR_COND directly. */
static bool logical(enum token_type t)
{
    switch (t) {
    case TOK_BIT_AND:
    case TOK_BIT_OR:
    case TOK_XOR:
        return 1;
    default:
        return comparison(t);
    }
}

static struct ir_node *zero_cond_immediate();
static uint64_t next_instr_idx();

/* Whether expression can be computed even if it is not needed:
   it has no side effects, does not read memory through pointers
   and does not divide. */
static bool is_safe_operand(struct ast_node *ast)
{
    switch (ast->type) {
    case AST_SYMBOL:
    case AST_INT:
    case AST_CHAR:
    case AST_BOOL:
    case AST_FLOAT:
        return 1;
    /* Conversion has no side effects. */
    case AST_IMPLICIT_CAST: {
        struct ast_implicit_cast *cast = ast->ast;
        return is_safe_operand(cast->body);
    }
    case AST_BINARY: {
        struct ast_binary *bin = ast->ast;
        switch (bin->op) {
        case TOK_EQ:
        case TOK_NEQ:
        case TOK_LT:
        case TOK_GT:
        case TOK_LE:
        case TOK_GE:
        case TOK_PLUS:
        case TOK_MINUS:
        case TOK_STAR:
        case TOK_BIT_AND:
        case TOK_BIT_OR:
        case TOK_XOR:
        case TOK_SHL:
        case TOK_SHR:
        case TOK_AND:
        case TOK_OR:
            return is_safe_operand(bin->lhs) && is_safe_operand(bin->rhs);
        default:
            return 0;
        }
    }
    case AST_PREFIX_UNARY: {
        struct ast_unary *u = ast->ast;
        return (u->op == TOK_MINUS || u->op == TOK_NOT || u->op == TOK_TILDE) &&
               is_safe_operand(u->operand);
    }
    default:
        return 0;
    }
}

/* a && b, a || b, where b is computed only if needed (C11, 6.5.13):

       t = a != 0
       if t == 0 (&&) or t != 0 (||) goto L
       t = b != 0
   L:  result is t */
static void emit_logical(struct ast_binary *ast, enum token_type op)
{
    uint64_t idx = ir_var_idx++;

    ir_last = ir_alloca_init(D_T_INT, /*ptr_depth=*/0, idx);
    ir_type_at(idx)->dt = D_T_INT;
    ir_type_map_update_max(idx);
    insert_last();

    visit(ast->lhs);
    ir_last = ir_store_sym_init(idx, ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate()));
    insert_last();

    struct ir_node *cond = ir_cond_init(
        ir_bin_init(op == TOK_AND ? TOK_EQ : TOK_NEQ, ir_sym_init(idx), ir_imm_int_init(0)),
        /* Set below. */-1
    );
    insert(cond);

    visit(ast->rhs);
    ir_last = ir_store_sym_init(idx, ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate()));
    insert_last();

    ((struct ir_cond *) cond->ir)->goto_label = next_instr_idx();

    ir_last = ir_sym_init(idx);
    ir_last_type = D_T_INT;
}

static void emit_bin(struct ast_binary *ast, enum token_type op)
{
    if ((op == TOK_AND || op == TOK_OR) && !is_safe_operand(ast->rhs)) {
        emit_logical(ast, op);
        return;
    }

    visit(ast->lhs);
    struct ir_node *lhs = ir_last;
    visit(ast->rhs);
    struct ir_node *rhs = ir_last;

    uint64_t       lptr = value_ptr_depth(lhs);
    uint64_t       rptr = value_ptr_depth(rhs);
    enum data_type dt   = ir_last_type;
    uint64_t       ptr  = 0;

    if (comparison(op)) {
        dt = D_T_INT; /* Or bool. */
    } else if (op == TOK_MINUS && lptr > 0 && rptr > 0) {
        /* Difference of pointers. */
        dt = D_T_LONG;
    } else if (lptr > 0 || rptr > 0) {
        /* Pointer arithmetic gives pointer. */
        struct ir_sym *p = (lptr > 0 ? lhs : rhs)->ir;
        dt  = ir_type_at(p->idx)->dt;
        ptr = lptr > 0 ? lptr : rptr;
    }

    ir_last_type = dt;
    ir_set_pending(ir_bin_init(op, lhs, rhs), dt, ptr);
}

static enum token_type parse_assign_to_arithmetic(enum token_type op)
{
    switch (op) {
    case TOK_MUL_ASSIGN:     return TOK_STAR;
    case TOK_DIV_ASSIGN:     return TOK_SLASH;
    case TOK_MOD_ASSIGN:     return TOK_MOD;
    case TOK_PLUS_ASSIGN:    return TOK_PLUS;
    case TOK_MINUS_ASSIGN:   return TOK_MINUS;
    case TOK_SHL_ASSIGN:     return TOK_SHL;
    case TOK_SHR_ASSIGN:     return TOK_SHR;
    case TOK_BIT_AND_ASSIGN: return TOK_BIT_AND;
    case TOK_BIT_OR_ASSIGN:  return TOK_BIT_OR;
    case TOK_XOR_ASSIGN:     return TOK_XOR;
    default:
        weak_unreachable("Should not reach there.");
    }
}

static void emit_assign_arith(struct ast_binary *ast, enum token_type op)
{
    /* Schema:

       x *= b + c + d
       %1 = evaluated <b + c + d>
       %2 = %0 (x) * %1 */
    visit(ast->lhs);
    struct ir_node *lhs = ir_last;
    visit(ast->rhs);
    struct ir_node *rhs = ir_last;

    assert(lhs->type == IR_SYM);
    struct ir_sym  *sym = lhs->ir;
    struct ir_node *bin = ir_bin_init(parse_assign_to_arithmetic(op), lhs, rhs);

    if (sym->deref) {
        /* *ptr += x, arr[i] += x store to the pointed memory. */
        ir_last = ir_store_init(sym_reload(lhs), bin);
        insert_last();
        ir_last = sym_reload(lhs);
        return;
    }

    ir_last = ir_store_sym_init(sym->idx, bin);
    insert_last();
    ir_last = ir_sym_init(sym->idx);
}

static bool is_assign_arith(enum token_type t)
{
    switch (t) {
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

static void visit_binary(struct ast_binary *ast)
{
    if (ast->op == TOK_ASSIGN) {
        emit_assign(ast);
        return;
    }

    if (is_assign_arith(ast->op)) {
        emit_assign_arith(ast, ast->op);
        return;
    }

    emit_bin(ast, ast->op);
}

static void visit_break(unused struct ast_break *ast)
{
    struct ir_node *ir = ir_jump_init(/* Not used for now. */-1);
    vector_push_back(ir_break_stack, ir);
    insert(ir);
}

static uint64_t next_instr_idx();

static void visit_goto(struct ast_goto *ast)
{
    struct ir_gen_label g = {
        .name = ast->label,
        .jmp  = ir_jump_init(/* Resolved by resolve_gotos(). */-1)
    };
    vector_push_back(ir_gotos, g);
    insert(g.jmp);
}

static void visit_label(struct ast_label *ast)
{
    struct ir_gen_label l = {
        .name = ast->label,
        .idx  = next_instr_idx()
    };
    vector_push_back(ir_labels, l);
}

static void resolve_gotos()
{
    vector_foreach(ir_gotos, i) {
        struct ir_gen_label *g     = &vector_at(ir_gotos, i);
        bool                 found = 0;

        vector_foreach(ir_labels, j) {
            if (!strcmp(vector_at(ir_labels, j).name, g->name)) {
                ((struct ir_jump *) g->jmp->ir)->idx = vector_at(ir_labels, j).idx;
                found = 1;
            }
        }
        if (!found)
            weak_unreachable("Label `%s` is not defined", g->name);
    }
}

static void visit_continue(unused struct ast_continue *ast)
{
    struct ir_node *ir = ir_jump_init(/* Not used for now. */-1);
    vector_push_back(ir_continue_stack, ir);
    insert(ir);
}

/* Index of the statement which is emitted next. */
static uint64_t next_instr_idx()
{
    return ir_last ? ir_last->instr_idx + 1 : 0;
}

/* Jumps of the current loop are those pushed since it began, that
   is from `mark` to the top of the stack. All of them go to `idx`.

   while () {
     continue;         | Level 0, resolved last
     while () {
       continue;       | Level 1, resolved first
       break;          | Level 1
     }
     break;            | Level 0
   } */
static void resolve_loop_jumps(ir_vector_t *stack, uint64_t mark, uint64_t idx)
{
    while (stack->count > mark) {
        struct ir_jump *jmp = vector_back(*stack)->ir;

        jmp->idx = idx;
        /* Target will be added during linkage based on index. */
        jmp->target = NULL;

        vector_pop_back(*stack);
    }
}

static struct ir_node *zero_cond_immediate()
{
    /* Pointer is compared with null pointer in full width. */
    if (value_ptr_depth(ir_last) > 0) {
        return ir_imm_long_init(0);
    }

    switch (ir_last_type) {
    case D_T_INT:
        return ir_imm_int_init(0);
    case D_T_FLOAT:
    case D_T_DOUBLE:
        return ir_imm_float_init(0.0);
    case D_T_CHAR:
        return ir_imm_char_init(0);
    case D_T_BOOL:
        return ir_imm_bool_init(0);
    case D_T_STRUCT:
    case D_T_VOID: /* Fall through. */
        /* Pointer is compared with null pointer. */
        return ir_imm_int_init(0);
    default:
        if (data_type_is_extended(ir_last_type)) {
            return ir_imm_int_init(0);
        }
        weak_unreachable("Unknown data type (numeric: %d)", ir_last_type);
    }
}

/* Accepted:

    - 1, 2.3, etc.
    - (1 + 2)

   Not accepted:

    - (a + (2 + 3))
    - (a + (b + c)) */
static bool is_leaf_expression(struct ast_node *ast)
{
    switch (ast->type) {
    case AST_CHAR:
    case AST_INT:
    case AST_FLOAT:
    case AST_SYMBOL:
    case AST_BOOL:
        return 1;
    case AST_PREFIX_UNARY:
    case AST_POSTFIX_UNARY: {
        struct ast_unary *unary = ast->ast;
        return is_leaf_expression(unary->operand);
    }
    case AST_BINARY: {
        struct ast_binary *bin = ast->ast;
        return logical(bin->op)
            && is_leaf_expression(bin->lhs)
            && is_leaf_expression(bin->rhs);
    }
    default:
        return 0;
    }
}

static struct ir_node *emit_leaf(struct ast_node *ast)
{
    switch (ast->type) {
    case AST_BINARY: {
        struct ast_binary *bin = ast->ast;
        if (is_assign_arith(bin->op)) {
            emit_assign_arith(bin, bin->op);
            return ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate());
        }
        visit(bin->lhs);
        struct ir_node *l = ir_last;
        visit(bin->rhs);
        struct ir_node *r = ir_last;
        return ir_bin_init(bin->op, l, r);
    }
    default:
        visit(ast);
        return ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate());
    }
}

/* This emits a statement-agnostic optimized condition.
 * Suitable for constructs: if, for, while, do-while. */
static struct ir_node *emit_condition(struct ast_node *cond, uint64_t goto_label)
{
    struct ir_node *branch = NULL;
    if (is_leaf_expression(cond)) {
        branch = ir_cond_init(emit_leaf(cond), goto_label);
    } else {
        visit_expr(cond);
        /* Result of comparison is 0 or 1, `!= 0` adds nothing. */
        if (ir_pending && ir_last->type == IR_BIN &&
            comparison(((struct ir_bin *) ir_last->ir)->op)) {
            ir_pending = 0;
            return ir_cond_init(ir_last, goto_label);
        }
        ir_materialize_last();
        branch = ir_cond_init(ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate()), goto_label);
    }
    return branch;
}


static void visit_for(struct ast_for *ast)
{
    /* Schema:

       L0:  init variable
       L1:  if condition is true jump to L3
       L2:  jump to L7 (exit label)
       L3:  body instr 1
       L4:  body instr 2
       L5:  increment
       L6:  jump to L1 (condition)
       L7:  after for instr

       Initial part is optional.

       `continue` jumps to L5, so the increment is not skipped,
       `break` jumps to L7. */

    /* Declaration of the loop is visible only in it. */
    ir_storage_scope_start();
    ir_meta_is_loop = 1;
    if (ast->init) {
        visit_discarded(ast->init);
    }
    ir_meta_is_loop = 0;

    /* Body starts with condition that is checked on each
      iteration. */
    uint64_t         next_iter_jump_idx = 0;
    uint64_t         breaks_mark        = ir_break_stack.count;
    uint64_t         continues_mark     = ir_continue_stack.count;
    struct ir_node *cond                = NULL;
    struct ir_node *exit_jmp            = NULL;
    struct ir_jump *exit_jmp_ptr        = NULL;
    if (ir_block_depth == 0) {
        ++ir_loop_idx;
    }

    ++ir_block_depth;
    /* Condition is optional. */
    if (ast->cond) {
        next_iter_jump_idx       = next_instr_idx();
        cond                     = emit_condition(ast->cond, -1);
        exit_jmp                 = ir_jump_init(/* Not used for now. */-1);
        exit_jmp_ptr             = exit_jmp->ir;
        struct ir_cond *cond_ptr = cond->ir;

        insert(cond);
        insert(exit_jmp);

        cond_ptr->goto_label = ir_last->instr_idx + 1;
    } else {
        next_iter_jump_idx = next_instr_idx();
    }

    visit(ast->body);

    /* The increment, or the jump to the condition if there is none. */
    resolve_loop_jumps(&ir_continue_stack, continues_mark, next_instr_idx());

    /* Increment is optional. */
    ir_meta_is_loop = 1;
    if (ast->increment) {
        visit_discarded(ast->increment);
    }
    ir_meta_is_loop = 0;

    ir_last = ir_jump_init(next_iter_jump_idx);

    if (ast->cond) {
        exit_jmp_ptr->idx = ir_last->instr_idx + 1;
    }

    insert_last();
    --ir_block_depth;
    ir_storage_scope_end();

    resolve_loop_jumps(&ir_break_stack, breaks_mark, next_instr_idx());
}

static void visit_while(struct ast_while *ast)
{
    /* Schema:

       L0: if condition is true jump to L2
       L1: jump to L5 (exit label)
       L2: body instr 1
       L3: body instr 2
       L4: jump to L0 (condition)
       L5: after while instr

       `continue` jumps to L0, `break` jumps to L5. */

    uint64_t next_iter_idx  = next_instr_idx();
    uint64_t breaks_mark    = ir_break_stack.count;
    uint64_t continues_mark = ir_continue_stack.count;

    if (ir_block_depth == 0) {
        ++ir_loop_idx;
    }

    ++ir_block_depth;

    ir_meta_is_loop = 1;
    struct ir_node *cond = emit_condition(ast->cond, -1);
    ir_meta_is_loop = 0;

    struct ir_cond *cond_ptr      = cond->ir;
    struct ir_node *exit_jmp      = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *exit_jmp_ptr  = exit_jmp->ir;

    insert(cond);
    insert(exit_jmp);

    cond_ptr->goto_label = exit_jmp->instr_idx + 1;

    visit(ast->body);

    struct ir_node *next_iter_jmp = ir_jump_init(next_iter_idx);
    insert(next_iter_jmp);
    --ir_block_depth;

    exit_jmp_ptr->idx = next_iter_jmp->instr_idx + 1;

    resolve_loop_jumps(&ir_continue_stack, continues_mark, next_iter_idx);
    resolve_loop_jumps(&ir_break_stack, breaks_mark, next_instr_idx());
}

static void visit_do_while(struct ast_do_while *ast)
{
    /* Schema:

       L0: body instr 1
       L1: body instr 2
       L2: allocate temporary for condition
       L3: store condition in temporary
       L4: if condition is true jump to L0
       L5: after do-while instr

       `continue` jumps to L2, so the condition is still checked,
       `break` jumps to L5. */

    uint64_t stmt_begin     = next_instr_idx();
    uint64_t breaks_mark    = ir_break_stack.count;
    uint64_t continues_mark = ir_continue_stack.count;

    if (ir_block_depth == 0) {
        ++ir_loop_idx;
    }

    ++ir_block_depth;
    visit(ast->body);

    resolve_loop_jumps(&ir_continue_stack, continues_mark, next_instr_idx());

    ir_meta_is_loop = 1;
    struct ir_node *cond = emit_condition(ast->cond, stmt_begin);
    ir_meta_is_loop = 0;

    insert(cond);
    --ir_block_depth;

    resolve_loop_jumps(&ir_break_stack, breaks_mark, next_instr_idx());
}

static void visit_if(struct ast_if *ast)
{
    /* Schema:

            if condition is true jump to L1
       L0:  jump to L3 (exit label)
       L1:  body instr 1 (first if stmt)
       L2:  body instr 2
       L3:  after if

       or
            if condition is true jump to L1
       L0:  jump to L4 (else label)
       L1:  body instr 1 (first if stmt)
       L2:  body instr 2
       L3:  jump to L6
       L4:  else body instr 1
       L5:  else body instr 2
       L6:  after if */

    ++ir_block_depth;

    struct ir_node *cond         = emit_condition(ast->cond, -1);
    struct ir_cond *cond_ptr     = cond->ir;
    struct ir_node *exit_jmp     = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *exit_jmp_ptr = exit_jmp->ir;

    /* Body starts after exit jump. */
    cond_ptr->goto_label = exit_jmp->instr_idx + 1;
    insert(cond);
    insert(exit_jmp);

    visit(ast->body);
    --ir_block_depth;

    /* Even with code like
       void f() { if (x) { f(); } }
       this will make us to jump to the `ret`
       instruction, which terminates each (regardless
       on the return type) function. */
    exit_jmp_ptr->idx = ir_last->instr_idx + 1;

    if (!ast->else_body) {
        return;
    }
    ++ir_block_depth;
    struct ir_node *else_jmp = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *else_jmp_ptr = else_jmp->ir;
    /* Index of this jump will be changed through pointer. */
    insert(else_jmp);

    /* Jump over the `then` statement to `else`. */
    exit_jmp_ptr->idx = ir_last->instr_idx + 1; /* +1 jump statement. */
    visit(ast->else_body);
    /* `then` part ends with jump over `else` part. */
    else_jmp_ptr->idx = ir_last->instr_idx + 1;

    --ir_block_depth;
}

static void visit_conditional(struct ast_conditional *ast)
{
    /* Schema:

       L0:  allocate temporary for result
       L1:  if condition is true jump to L3
       L2:  jump to L6
       L3:  lhs instr 1
       L4:  store lhs to temporary
       L5:  jump to L8
       L6:  rhs instr 1
       L7:  store rhs to temporary
       L8:  after conditional operator, result is temporary */

    uint64_t          idx         = ir_var_idx++;
    struct ir_node   *alloca_node = ir_alloca_init(D_T_UNKNOWN, /*ptr_depth=*/0, idx);
    struct ir_alloca *alloca      = alloca_node->ir;

    ir_last = alloca_node;
    insert_last();

    ++ir_block_depth;
    struct ir_node *cond         = emit_condition(ast->cond, -1);
    struct ir_cond *cond_ptr     = cond->ir;
    struct ir_node *else_jmp     = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *else_jmp_ptr = else_jmp->ir;

    cond_ptr->goto_label = else_jmp->instr_idx + 1;
    insert(cond);
    insert(else_jmp);

    visit_expr(ast->lhs);
    alloca->dt = ir_last_type;
    alloca->ptr_depth = ir_pending ? ir_pending_ptr_depth : value_ptr_depth(ir_last);
    ir_type_at(idx)->dt = alloca->dt;
    ir_type_at(idx)->ptr_depth = alloca->ptr_depth;
    ir_type_map_update_max(idx);
    store_to_var(idx);

    struct ir_node *end_jmp     = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *end_jmp_ptr = end_jmp->ir;
    insert(end_jmp);

    else_jmp_ptr->idx = end_jmp->instr_idx + 1;

    visit_expr(ast->rhs);
    store_to_var(idx);

    end_jmp_ptr->idx = ir_last->instr_idx + 1;
    --ir_block_depth;

    ir_last = ir_sym_init(idx);
    ir_last_type = alloca->dt;
}

static void visit_switch(struct ast_switch *ast)
{
    /* Schema:

       L0:  allocate temporary for condition
       L1:  store condition in temporary
       L2:  if temporary == value 1 jump to L5
       L3:  if temporary == value 2 jump to L6
       L4:  jump to L7 (default label or exit)
       L5:  case 1 body instr 1
       L6:  case 2 body instr 1
       L7:  default body instr 1
       L8:  after switch instr

       Bodies follow each other, so control falls through
       from one label to the next one. `break` jumps to L8,
       `continue` belongs to enclosing loop. */

    struct ast_compound *cases       = ast->cases->ast;
    uint64_t             breaks_mark = ir_break_stack.count;
    uint64_t             idx         = ir_var_idx++;
    struct ir_node     **dispatch    = alloca(cases->size * sizeof (struct ir_node *));

    if (!dispatch && cases->size > 0) {
        weak_unreachable("Something funny happened.");
    }

    visit(ast->cond);
    struct ir_node *value = ir_last;
    /* Case values are compared at width of condition. */
    bool            wide  = data_type_size[ir_last_type] == 8;

    ir_last = ir_alloca_init(ir_last_type, /*ptr_depth=*/0, idx);
    ir_type_at(idx)->dt = ir_last_type;
    ir_type_map_update_max(idx);
    insert_last();
    ir_last = ir_store_sym_init(idx, value);
    insert_last();

    struct ast_case *dflt = NULL;

    for (uint64_t i = 0; i < cases->size; ++i) {
        struct ast_case *label = cases->stmts[i]->ast;

        if (!label->value) {
            dflt = label;
            dispatch[i] = NULL;
            continue;
        }

        int64_t v = 0;
        if (!const_int(label->value, &v)) {
            weak_unreachable("Case value is not constant.");
        }

        struct ir_node *imm = wide
            ? ir_imm_long_init(v)
            : ir_imm_int_init((int32_t) v);
        dispatch[i] = ir_cond_init(
            ir_bin_init(TOK_EQ, ir_sym_init(idx), imm),
            /*Not used for now.*/-1
        );
        insert(dispatch[i]);
    }

    /* To default label, or out of switch. */
    struct ir_node *dflt_jmp     = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *dflt_jmp_ptr = dflt_jmp->ir;
    insert(dflt_jmp);

    ++ir_block_depth;
    for (uint64_t i = 0; i < cases->size; ++i) {
        struct ast_case *label = cases->stmts[i]->ast;
        uint64_t         begin = next_instr_idx();

        if (label == dflt) {
            dflt_jmp_ptr->idx = begin;
        } else {
            struct ir_cond *cond = dispatch[i]->ir;
            cond->goto_label = begin;
        }

        visit(label->body);
    }
    --ir_block_depth;

    uint64_t end = next_instr_idx();

    if (!dflt) {
        dflt_jmp_ptr->idx = end;
    }

    resolve_loop_jumps(&ir_break_stack, breaks_mark, end);
}

static void visit_ret(struct ast_ret *ast)
{
    memset(&ir_last, 0, sizeof (ir_last));
    if (ast->op) {
        visit_expr(ast->op);
    }
    /* Calls are looked up by name only in statements and stores,
       conversions need a variable of the target type. */
    if (ir_pending && ir_last->type == IR_BIN && ir_pending_dt == ir_fn_ret_dt &&
        ir_pending_ptr_depth == ir_fn_ret_ptr && (ir_fn_ret_dt != D_T_STRUCT || ir_fn_ret_ptr > 0)) {
        ir_pending = 0;
    }
    ir_materialize_last();
    ir_last = ir_ret_init(ir_last);
    insert_last();
}

static void visit_sym(struct ast_sym *ast)
{
    struct ir_gen_name name = {0};

    /* Function designator is the address of function. */
    if (!name_lookup(ast->value, &name)) {
        struct ir_gen_global fn = {
            .sym      = ast->value,
            .dt       = D_T_CHAR,
            .is_array = 1
        };
        visit_global_sym(&fn);
        return;
    }

    if (!name.local) {
        visit_global_sym(&name.global);
        return;
    }

    uint64_t idx = name.local->sym_idx;
    ir_last = ir_sym_init(idx);
    ir_last_type = ir_type_at(idx)->dt;
}

static void visit_unary_arith(enum token_type op, bool postfix, int64_t step)
{
    struct ir_node *sym_node = ir_last;
    struct ir_sym  *sym      = ir_last->ir;
    enum data_type  dt       = ir_last_type;
    uint64_t        old      = 0;

    /* Value of x++ is x before increment. Variable with static
       storage is read through its address, so type of the value
       is the pointed type: `*p++` of global `char *p` loads char. */
    if (postfix) {
        uint64_t depth = value_ptr_depth(sym_node);
        old = ir_var_idx++;
        ir_last = ir_alloca_init(dt, depth, old);
        struct type t = *ir_type_at(sym->idx);
        *ir_type_at(old) = t;
        ir_type_at(old)->ptr_depth = depth;
        ir_type_map_update_max(old);
        insert_last();
        ir_last = ir_store_sym_init(old, sym_reload(sym_node));
        insert_last();
    }

    /* Floating point variable is moved by 1.0. */
    bool fp = data_type_is_float(dt) && value_ptr_depth(sym_node) == 0;

    ir_last = ir_bin_init(
        op == TOK_INC
            ? TOK_PLUS
            : TOK_MINUS, sym_node, fp ? ir_imm_float_init((double) step) : ir_imm_int_init(step)
    );
    /* (*ptr)++, arr[i]++ store to the pointed memory. */
    ir_last = sym->deref
        ? ir_store_init(sym_reload(sym_node), ir_last)
        : ir_store_sym_init(sym->idx, ir_last);
    insert_last();

    if (postfix) {
        ir_last = ir_sym_init(old);
    } else {
        ir_last = sym->deref ? sym_reload(sym_node) : ir_sym_init(sym->idx);
    }
    ir_last_type = dt;
}

static void visit_unary_pointer(enum token_type op, bool immediate)
{
    assert(
        ir_last->type == IR_SYM &&
        "Address can be taken only of variable."
    );
    struct ir_node *sym_node = ir_last;
    struct ir_sym  *sym      = ir_last->ir;

    /* If we reached "leaf" of unary statement, we are not
       forced to allocate new variable. */
    if (immediate) {
        ir_last = ir_sym_init(sym->idx);
    } else {
        /* Value of operand is kept in temporary. */
        uint64_t next_idx = ir_var_idx++;
        uint64_t depth    = value_ptr_depth(sym_node);
        ir_last = ir_alloca_init(ir_type_at(sym->idx)->dt, depth, next_idx);
        insert_last();
        ir_last = ir_store_sym_init(next_idx, sym_node);
        insert_last();
        ir_last = ir_sym_init(next_idx);
        /* Map may be moved by ir_type_at(next_idx). */
        enum data_type dt = ir_type_at(sym->idx)->dt;
        ir_type_at(next_idx)->dt = dt;
        ir_type_at(next_idx)->ptr_depth = depth;
        ir_type_map_update_max(next_idx);
    }

    struct ir_sym *new_s = ir_last->ir;
    if (immediate) {
        struct type t = *ir_type_at(sym->idx);
        *ir_type_at(new_s->idx) = t;
        ir_type_map_update_max(new_s->idx);
    }
    new_s->deref   = op == TOK_STAR;
    new_s->addr_of = op == TOK_BIT_AND;
}

/* -x, !x and ~x are computed in temporary as

     -x : 0 - x
     !x : x == 0
     ~x : x ^ -1 */
static void emit_unary_arith(enum token_type op)
{
    struct ir_node *operand = ir_last;
    enum data_type  dt      = op == TOK_NOT ? D_T_INT : ir_last_type;
    struct ir_node *bin     = NULL;

    switch (op) {
    case TOK_MINUS:
        /* 0 - x gives +0.0 for x = +0.0, so floats are multiplied. */
        bin = data_type_is_float(dt) && value_ptr_depth(operand) == 0
            ? ir_bin_init(TOK_STAR, operand, ir_imm_float_init(-1.0))
            : ir_bin_init(TOK_MINUS, zero_cond_immediate(), operand);
        break;
    case TOK_NOT:
        bin = ir_bin_init(TOK_EQ, operand, zero_cond_immediate());
        break;
    case TOK_TILDE:
        bin = ir_bin_init(TOK_XOR, operand, ir_imm_int_init(-1));
        break;
    default:
        weak_unreachable("Unknown operator `%s`", tok_to_string(op));
    }

    ir_last_type = dt;
    ir_set_pending(bin, dt, /*ptr_depth=*/0);
}

static void visit_unary(struct ast_unary *ast, bool postfix, bool discarded)
{
    struct ir_gen_name name = {0};

    /* Address of object with static storage. */
    if (ast->op == TOK_BIT_AND && ast->operand->type == AST_SYMBOL &&
        name_lookup(((struct ast_sym *) ast->operand->ast)->value, &name) && !name.local) {
        ir_last = ir_sym_init(emit_global_addr(&name.global));
        ir_last_type = name.global.dt;
        return;
    }

    visit(ast->operand);

    switch (ast->op) {
    case TOK_MINUS:
    case TOK_NOT:
    case TOK_TILDE: /* Fall through. */
        emit_unary_arith(ast->op);
        return;
    default:
        break;
    }

    assert((
        ir_last->type == IR_SYM
    ) && (
        "Unary operator expects variable argument."
    ));

    enum token_type op = ast->op;

    switch (op) {
    /* Arithmetic operations. */
    case TOK_INC:
    case TOK_DEC:
        visit_unary_arith(op, postfix && !discarded, ast->step);
        break;
    /* Pointer operations. */
    case TOK_STAR:    /* * */
    case TOK_BIT_AND: /* & */
        if (op == TOK_BIT_AND && ast->operand->type == AST_ARRAY_ACCESS) {
            ((struct ir_sym *) ir_last->ir)->deref = 0;
        } else {
            /* Value of object with static storage is already
               read through its address. */
            visit_unary_pointer(op, ast->operand->type == AST_SYMBOL && !name.global.sym &&
                name_lookup(((struct ast_sym *) ast->operand->ast)->value, &name) && name.local);
        }
        break;
    default:
        weak_unreachable("Unknown operator `%s`", tok_to_string(op));
    }
}

static void visit_struct_decl(unused struct ast_struct_decl *ast)
{}

static void emit_var(struct ast_var_decl *ast)
{
    uint64_t next_idx = ir_var_idx++;
    ir_last = ir_alloca_init(ast->dt, ast->ptr_depth, next_idx);
    ir_type_at(next_idx)->dt = ast->dt;
    ir_type_at(next_idx)->ptr_depth = ast->ptr_depth;
    ir_type_map_update_max(next_idx);

    /* Used as function argument or as function body statement. */
    insert_last();
    ir_storage_push(ast->name, next_idx, ast->dt, ast->ptr_depth, ir_last);

    if (ast->body) {
        visit_expr(stored_value(ast->body, ast->dt, ast->ptr_depth));
        store_to_var(next_idx);
    }
}

static void visit_var_decl(struct ast_var_decl *ast)
{
    if (!ir_in_fn || ast->storage != AST_STORAGE_AUTO) {
        define_global(ast->name, ast->storage, ast->is_thread_local, ast->dt, ast->ptr_depth, NULL, ast->body);
        return;
    }

    /* String literal has static storage, pointer to it is
       stored as any other value. */
    emit_var(ast);
}

/* Example. Decide, how to store indices list.

   int mem[1][2][3];
   mem[0][0][1] = 6;
   mem[0][1][2] = 9;

   alloca [1 * 2 * 3] %0
   %1 = load %0 [0 * 1 + 0 * 2 + 1]
       /// Stride = 1
       ///
       /// [ ][ ][ ][ ][ ][ ]
       ///     ^
       ///     Store there
   store %1 6
   %2 = load %0 [0 * 1 + 1 * 2 + 2]
       /// Stride = 4
       ///
       /// [ ][ ][ ][ ][ ][ ]
       ///              ^
       ///              Store there
   store %2 9
*/
static void visit_array_decl(struct ast_array_decl *ast)
{
    assert(ast->arity->type == AST_COMPOUND_STMT && "Array declarator expects compound ast enclosure list.");

    if (!ir_in_fn || ast->storage != AST_STORAGE_AUTO) {
        define_global(ast->name, ast->storage, ast->is_thread_local, ast->dt, ast->ptr_depth, ast->arity, ast->body);
        return;
    }

    uint64_t             next_idx  = ir_var_idx++;
    struct ast_compound *enclosure = ast->arity->ast;

    assert(enclosure->size <= 16 && "Maximum array depth limited to 16.");

    uint64_t *lvls = alloca(enclosure->size * sizeof (uint64_t));
    if (!lvls) {
        weak_unreachable("Something funny happened.");
    }

    for (uint64_t i = 0; i < enclosure->size; ++i) {
        struct ast_int *num = enclosure->stmts[i]->ast;
        lvls[i] = num->value;
    }

    /* Element of array of pointers is 8 bytes, which is the
       size of `long`. Its type is known by pointer to it. */
    enum data_type elem_dt = ast->ptr_depth > 0 ? D_T_LONG : ast->dt;

    ir_last = ir_alloca_array_init(elem_dt, lvls, enclosure->size, next_idx);
    insert_last();
    /* Array used as value is pointer to its first element. */
    ir_type_at(next_idx)->dt = ast->dt;
    ir_type_at(next_idx)->ptr_depth = ast->ptr_depth + 1;
    ir_type_map_update_max(next_idx);

    ir_storage_push(ast->name, next_idx, ast->dt, ast->ptr_depth, ir_last);
}

/* Element of array or pointer with static storage:
   address of element is base + index * sizeof (element). */
static void visit_global_access(struct ir_gen_global *g, struct ast_compound *indices)
{
    if (indices->size != 1)
        weak_unreachable("Multidimensional access to `%s` is not supported", g->sym);

    uint64_t base_idx = emit_global_addr(g);
    /* Array is the address of the elements, pointer holds it. */
    struct ir_node *base = g->is_array ? ir_sym_init(base_idx) : ir_sym_ptr_init(base_idx);
    uint64_t elem_ptr = g->is_array ? g->ptr_depth : g->ptr_depth - 1;

    if (!g->is_array && g->ptr_depth == 0) {
        weak_unreachable("`%s` is not an array or pointer", g->sym);
    }

    visit(indices->stmts[0]);
    struct ir_node *idx = ir_last;

    uint64_t elem_size = global_elem_size(g->dt, elem_ptr);
    if (elem_size > 1) {
        uint64_t off_idx = ir_var_idx++;

        ir_last = ir_alloca_init(D_T_INT, /*ptr_depth=*/0, off_idx);
        ir_type_at(off_idx)->dt = D_T_INT;
        ir_type_map_update_max(off_idx);
        insert_last();
        ir_last = ir_store_sym_init(
            off_idx,
            ir_bin_init(TOK_STAR, idx, ir_imm_int_init(elem_size))
        );
        insert_last();
        idx = ir_sym_init(off_idx);
    }

    uint64_t next_idx = ir_var_idx++;

    ir_last = ir_alloca_init(g->dt, elem_ptr + 1, next_idx);
    ir_type_at(next_idx)->dt = g->dt;
    ir_type_at(next_idx)->ptr_depth = elem_ptr + 1;
    ir_type_map_update_max(next_idx);
    insert_last();
    ir_last = ir_store_init(ir_sym_init(next_idx), ir_bin_init(TOK_PLUS, base, idx));
    insert_last();
    ir_last = ir_sym_ptr_init(next_idx);
    ir_last_type = g->dt;
}

static void visit_array_access(struct ast_array_access *ast)
{
    /* First just assume one-dimensional array.
       Next extend to multi-dimensional. */

    struct ir_gen_name        name    = {0};
    struct ast_compound      *indices = ast->indices->ast;

    if (!name_lookup(ast->name, &name)) {
        weak_unreachable("Unknown name `%s`", ast->name);
    }

    if (!name.local) {
        visit_global_access(&name.global, indices);
        return;
    }

    struct ir_storage_record *record  = name.local;

    if (indices->size == 1) {
        visit(indices->stmts[0]);
        struct ir_node *idx = ir_last;

        /* Index of array is scaled by element size during code
           generation, but pointer is just a number. So p[i] is
           p + i * sizeof (*p). */
        uint64_t elem_size = record->ptr_depth > 1
            ? 8
            : (uint64_t) data_type_size[record->dt];

        if (record->ir->type != IR_ALLOCA_ARRAY && record->ptr_depth > 0 && elem_size > 1) {
            uint64_t off_idx = ir_var_idx++;

            ir_last = ir_alloca_init(D_T_INT, /*ptr_depth=*/0, off_idx);
            ir_type_at(off_idx)->dt = D_T_INT;
            ir_type_map_update_max(off_idx);
            insert_last();
            ir_last = ir_store_sym_init(
                off_idx,
                ir_bin_init(TOK_STAR, idx, ir_imm_int_init(elem_size))
            );
            insert_last();
            idx = ir_sym_init(off_idx);
        }

        uint64_t next_idx = ir_var_idx++;
        /* Pointer to element: element of `char *a[2]` is `char *`,
           of `char **p` is `char *` too. */
        uint64_t elem_ptr = record->ir->type == IR_ALLOCA_ARRAY
            ? record->ptr_depth + 1
            : record->ptr_depth;

        ir_last = ir_alloca_init(record->dt, elem_ptr, next_idx);
        ir_type_at(next_idx)->dt = record->dt;
        ir_type_at(next_idx)->ptr_depth = elem_ptr;
        ir_type_map_update_max(next_idx);
        insert_last();
        ir_last = ir_store_init(
            ir_sym_init(next_idx),
            ir_bin_init(
                TOK_PLUS,
                ir_sym_init(record->sym_idx),
                idx
            )
        );
        insert_last();
        ir_last = ir_sym_ptr_init(next_idx);
        ir_last_type = record->dt;
    }
}

static void visit_member(unused struct ast_member *ast)
{}

static bool is_void_call(struct ast_node *s)
{
    if (s->type != AST_FUNCTION_CALL) {
        return 0;
    }
    struct ast_fn_call *call = s->ast;
    enum data_type      dt   = call->callee ? call->ret_dt : load_return_type(call->name);
    uint64_t            ptr  = call->callee ? call->ret_ptr_depth : load_return_ptr_depth(call->name);
    return dt == D_T_VOID && ptr == 0;
}

static void visit_compound(struct ast_compound *ast)
{
    /* Arguments are visible in the body of function, which
       is the only scope around them. */
    bool scope = ir_in_fn && ir_in_body;

    if (scope) {
        ir_storage_scope_start();
    }

    for (uint64_t i = 0; i < ast->size; ++i) {
        struct ast_node *s = ast->stmts[i];
        /* Value of comma operator. */
        if (ast->is_comma && i + 1 == ast->size) {
            if (!is_void_call(s)) {
                visit(s);
                break;
            }
            /* `(f(), g())`, where `g` returns void, has no value
               to store. It is a statement, followed by unused 0. */
            ir_is_global_scope = 1;
            visit(s);
            ir_is_global_scope = 0;
            ir_last = ir_imm_int_init(0);
            ir_last_type = D_T_INT;
            break;
        }
        if (s->type == AST_FUNCTION_CALL) {
            ir_is_global_scope = 1;
            visit(s);
            ir_is_global_scope = 0;
        } else {
            visit_discarded(s);
        }
    }

    if (scope) {
        ir_storage_scope_end();
    }
}

static bool has_jump_to(struct ir_node *it, uint64_t idx)
{
    for (; it; it = it->next) {
        if (it->type == IR_JUMP && ((struct ir_jump *) it->ir)->idx == idx) {
            return 1;
        }
        if (it->type == IR_COND && ((struct ir_cond *) it->ir)->goto_label == idx) {
            return 1;
        }
    }
    return 0;
}

static void visit_fn_decl(struct ast_fn_decl *decl)
{
    if (decl->variadic) {
        hashmap_put(
            &ir_fn_variadic, crc32_string(decl->name),
            ((struct ast_compound *) decl->args->ast)->size + 1
        );
    }

    ir_fn_name = decl->name;

    /* Prototype. Only return type is needed for calls,
       which can precede function definition. */
    if (!decl->body) {
        store_return_type(decl->name, decl->data_type, decl->ptr_depth);
        vector_push_back(ir_fn_protos, ir_fn_decl_init(
            decl->data_type,
            decl->ptr_depth,
            strdup(decl->name),
            /*args=*/NULL,
            /*body=*/NULL
        ));
        return;
    }

    reset_fn_state();
    ir_in_fn = 1;
    ir_fn_ret_dt = decl->data_type;
    ir_fn_ret_ptr = decl->ptr_depth;

    ir_in_body = 0;
    visit(decl->args);
    ir_in_body = 1;
    struct ir_node *args = ir_first;

    ir_first = NULL;
    ir_last = NULL;
    ir_prev = NULL;
    ir_save_first = 1;

    ir_reset_state();

    store_return_type(decl->name, decl->data_type, decl->ptr_depth);

    visit(decl->body);
    resolve_gotos();
    if (decl->data_type == D_T_VOID && decl->ptr_depth == 0) {
        insert(ir_ret_init(NULL));
    } else if (has_jump_to(ir_first, next_instr_idx()) ||
               (!strcmp(decl->name, "main") && (!ir_last || ir_last->type != IR_RET))) {
        /* Reaching the end of main() returns 0 (C11, 5.1.2.2.3).

           Jump past the last statement, like in

             int f(int x) { if (x) { return 1; } else { return 2; } }

           needs statement to land. Flowing off the end of non-void
           function is undefined behavior, so zero is returned. */
        switch (decl->data_type) {
        case D_T_INT:
        case D_T_FLOAT:
        case D_T_DOUBLE:
        case D_T_CHAR:
        case D_T_BOOL: /* Fall through. */
            ir_last_type = decl->data_type;
            break;
        default:
            ir_last_type = D_T_INT;
            break;
        }
        insert(ir_ret_init(zero_cond_immediate()));
    }

    struct ir_node *body = ir_first;

    struct ir_node *fn_decl = ir_fn_decl_init(
        decl->data_type,
        decl->ptr_depth,
        /* Duplicate to not be depended on AST string values (after free). */
        strdup(decl->name),
        args,
        body
    );
    fn_decl->line_no = ir_line_no;
    ((struct ir_fn_decl *) fn_decl->ir)->is_static = decl->storage == AST_STORAGE_STATIC;
    ((struct ir_fn_decl *) fn_decl->ir)->variadic = decl->variadic;
    ir_in_fn = 0;

    vector_push_back(
        ir_fn_decls,
        fn_decl
    );

    ir_storage_reset();
}

/* Call. Type of call through pointer is known only here. */
static struct ir_node *ir_indirect_call_init(
    char           *name,
    struct ir_node *args,
    enum data_type  ret_dt,
    uint64_t        ret_ptr
) {
    struct ir_node    *call = ir_fn_call_init(name, args);
    struct ir_fn_call *c    = call->ir;

    bool     ok    = 0;
    uint64_t named = name[0] ? hashmap_get(&ir_fn_variadic, crc32_string(name), &ok) : 0;
    if (ok && named > 0) {
        c->variadic   = 1;
        c->named_args = (uint32_t) (named - 1);
    }

    if (name[0] == '\0') {
        c->type_info.dt        = ret_dt;
        c->type_info.ptr_depth = ret_ptr;
        c->type_info.bytes     = ret_ptr > 0 ? 8 : (ret_dt == D_T_VOID ? 0 : ir_type_size(ret_dt));
    }
    return call;
}

static void visit_fn_call(struct ast_fn_call *ast)
{
    struct ast_compound *args_ast   = ast->args->ast;
    struct ir_node      *args       = NULL;
    struct ir_node      *args_start = NULL;
    /* Only this call is a statement, calls in arguments
       are values: f(g()). */
    bool                 statement  = ir_is_global_scope;

    ir_is_global_scope = 0;

    /* Called pointer goes first. */
    if (ast->callee) {
        visit(ast->callee);
        args = ir_last;
        args_start = args;
    }

    for (uint64_t i = 0; i < args_ast->size; ++i) {
        visit(args_ast->stmts[i]);

        /* Immediate is binary64, it is passed as `float`. */
        if (ir_last->type == IR_IMM && ir_last_type == D_T_FLOAT) {
            struct ir_imm *imm = ir_last->ir;
            if (imm->type == IMM_FLOAT) {
                imm->single = 1;
            }
        }

        /* `float` variable converted to `double` is passed in
           double precision, through variable of that type. */
        if (ir_last->type == IR_SYM && ir_last_type == D_T_DOUBLE && value_ptr_depth(ir_last) == 0 &&
            ir_type_at(((struct ir_sym *) ir_last->ir)->idx)->dt == D_T_FLOAT) {
            ir_set_pending(ir_last, D_T_DOUBLE, 0);
            ir_materialize_last();
        }

        if (args == NULL) {
            args = ir_last;
            args_start = args;
        } else {
            args->next = ir_last;
            args = args->next;
        }
    }

    enum data_type ret_dt  = ast->callee ? ast->ret_dt : load_return_type(ast->name);
    uint64_t       ret_ptr = ast->callee ? ast->ret_ptr_depth : load_return_ptr_depth(ast->name);
    /* Duplicate to not be depended on AST string values (after free). */
    char *fcall_name = strdup(ast->callee ? "" : ast->name);

    if (statement) {
        ir_last = ir_indirect_call_init(fcall_name, args_start, ret_dt, ret_ptr);
        insert(ir_last);
    } else {
        ir_set_pending(
            ir_indirect_call_init(fcall_name, args_start, ret_dt, ret_ptr),
            ret_dt, ret_ptr
        );
    }

    ir_last_type = ret_dt;
}

static void visit_node(struct ast_node *ast);

/* Diagnostics refer to the file of visited node. */
static void visit(struct ast_node *ast)
{
    visit_expr(ast);
    ir_materialize_last();
}

static void visit_expr(struct ast_node *ast)
{
    const char *file = weak_source_filename();
    if (ast->file) {
        weak_set_source_filename(ast->file);
    }
    visit_node(ast);
    weak_set_source_filename(file);
}

static void visit_node(struct ast_node *ast)
{
    assert(ast);

    uint32_t parent_line = ir_line_no;
    if (ast->line_no) {
        ir_line_no = ast->line_no;
    }

    /* Only the visited expression itself is discarded,
       not its operands. */
    bool discarded = ir_value_discarded;
    ir_value_discarded = 0;

    void *ptr = ast->ast;
    switch (ast->type) {
    case AST_CHAR:            visit_char(ptr); break;
    case AST_INT:             visit_int(ptr); break;
    case AST_FLOAT:           visit_float(ptr); break;
    case AST_STRING:          visit_string(ptr); break;
    case AST_BOOL:            visit_bool(ptr); break;
    case AST_SYMBOL:          visit_sym(ptr); break;
    case AST_VAR_DECL:        ir_local_attr = ast->sym_attr; visit_var_decl(ptr); break;
    case AST_ARRAY_DECL:      ir_local_attr = ast->sym_attr; visit_array_decl(ptr); break;
    case AST_STRUCT_DECL:     visit_struct_decl(ptr); break;
    case AST_BREAK_STMT:      visit_break(ptr); break;
    case AST_GOTO_STMT:       visit_goto(ptr); break;
    case AST_LABEL_STMT:      visit_label(ptr); break;
    case AST_CONTINUE_STMT:   visit_continue(ptr); break;
    case AST_BINARY:          visit_binary(ptr); break;
    case AST_PREFIX_UNARY:    visit_unary(ptr, /*postfix=*/0, discarded); break;
    case AST_POSTFIX_UNARY:   visit_unary(ptr, /*postfix=*/1, discarded); break;
    case AST_ARRAY_ACCESS:    visit_array_access(ptr); break;
    case AST_MEMBER:          visit_member(ptr); break;
    case AST_IF_STMT:         visit_if(ptr); break;
    case AST_CONDITIONAL:     visit_conditional(ptr); break;
    case AST_SWITCH_STMT:     visit_switch(ptr); break;
    case AST_FOR_STMT:        visit_for(ptr); break;
    case AST_WHILE_STMT:      visit_while(ptr); break;
    case AST_DO_WHILE_STMT:   visit_do_while(ptr); break;
    case AST_RETURN_STMT:     visit_ret(ptr); break;
    case AST_COMPOUND_STMT:   visit_compound(ptr); break;
    case AST_FUNCTION_DECL:   visit_fn_decl(ptr); break;
    case AST_FUNCTION_CALL:   visit_fn_call(ptr); break;
    case AST_IMPLICIT_CAST:   visit_cast(ptr); break;
    default:
        weak_unreachable("Wrong AST type (numeric: %d).", ast->type);
    }

    ir_line_no = parent_line;
}



/* To ease IR access by instruction index, we maintain hashmap. */
really_inline static void link_stmt_map(hashmap_t *stmt_map, struct ir_node *ir)
{
    hashmap_init(stmt_map, 128);

    while (ir) {
        hashmap_put(stmt_map, ir->instr_idx, (uint64_t) ir);
        /* Clear all CFG information. */
        vector_free(ir->cfg.preds);
        vector_free(ir->cfg.succs);
        vector_free(ir->jump_refs);
        ir = ir->next;
    }
}

really_inline static struct ir_node *link_target(hashmap_t *stmt_map, uint64_t jmp)
{
    bool     ok   = 0;
    uint64_t addr = hashmap_get(stmt_map, jmp, &ok);

    assert(ok);

    return (struct ir_node *) addr;
}

really_inline static void link_jmp(hashmap_t *stmt_map, struct ir_node *stmt)
{
    struct ir_jump *jump = stmt->ir;
    jump->target = link_target(stmt_map, jump->idx);

    ir_vector_t *preds = &jump->target->cfg.preds;
    vector_push_back(stmt->cfg.succs, jump->target);
    vector_push_back(*preds, stmt);
    vector_push_back(jump->target->jump_refs, stmt);
}

/* Return statement cannot have control flow successors.
   Also we cannot reach one return from another. */
really_inline static void link_ret(struct ir_node *stmt)
{
    ir_vector_t *succs = &stmt->cfg.succs;
    ir_vector_t *preds = &stmt->cfg.preds;

    vector_free(*succs);
    vector_foreach_back(*preds, i) {
        struct ir_node *pred = vector_at(*preds, i);
        switch (pred->type) {
        case IR_RET:
            vector_erase(*preds, i);
            break;
        default:
            break;
        }
    }
}

really_inline static void link_cond(hashmap_t *stmt_map, struct ir_node *stmt)
{
    struct ir_cond *cond = stmt->ir;

    uint64_t to = cond->goto_label;
    cond->target = link_target(stmt_map, to);

    /* Condition's successor could point to nowhere if placed as
       last IR statement in the function.

       Example:
       void f() {
           ...
           do {
               ...
           } while (0); // ir_cond is a last statement in the program.
       }*/
    if (cond->target) {
        vector_push_back(stmt->cfg.succs, cond->target);
    }
    if (stmt->next) {
        vector_push_back(stmt->cfg.succs, stmt->next);
    }

    ir_vector_t *prevs = &cond->target->cfg.preds;
    vector_push_back(*prevs, stmt);
    vector_push_back(cond->target->jump_refs, stmt);
}

really_inline static void link_stmt(struct ir_node *stmt)
{
    if (stmt->next)
        vector_push_back(stmt->cfg.succs, stmt->next);
}

/* Number statements by their position in the list.

   The CFG links a statement with its fall through predecessor by
   index, and the dominator tree indexes statements by position, so
   both need dense indices in list order. Optimizations move, insert
   and remove statements, so this is reestablished on each build.
   Jump targets are resolved by index first (on the first build only
   indices are known) and then follow the statements they point to. */
static void renumber(struct ir_fn_decl *decl)
{
    struct ir_node *it      = NULL;
    uint64_t        idx     = 0;
    hashmap_t       old_map = {0};

    hashmap_init(&old_map, 128);

    for (it = decl->body; it; it = it->next) {
        hashmap_put(&old_map, it->instr_idx, (uint64_t) it);
    }

    for (it = decl->body; it; it = it->next) {
        if (it->type == IR_JUMP) {
            struct ir_jump *jump = it->ir;
            if (!jump->target) {
                jump->target = link_target(&old_map, jump->idx);
            }
        }

        if (it->type == IR_COND) {
            struct ir_cond *cond = it->ir;
            if (!cond->target) {
                cond->target = link_target(&old_map, cond->goto_label);
            }
        }
    }

    for (it = decl->body; it; it = it->next) {
        it->instr_idx = idx++;
    }

    for (it = decl->body; it; it = it->next) {
        if (it->type == IR_JUMP) {
            struct ir_jump *jump = it->ir;
            jump->idx = jump->target->instr_idx;
        }

        if (it->type == IR_COND) {
            struct ir_cond *cond = it->ir;
            cond->goto_label = cond->target->instr_idx;
        }
    }

    hashmap_destroy(&old_map);
}

static void link(struct ir_fn_decl *decl)
{
    struct ir_node *it       = decl->body;
    hashmap_t       stmt_map = {0};

    renumber(decl);

    link_stmt_map(&stmt_map, it);

    hashmap_foreach(&stmt_map, k, v) {
        (void) k;
        struct ir_node *stmt = (struct ir_node *) v;

        /* Link previous. If we have return statement,
           some predecessors will be dropped. */
        if (stmt->instr_idx > 0) {
            struct ir_node *prev = link_target(&stmt_map, stmt->instr_idx - 1);

            if (prev->type != IR_JUMP) {
                vector_push_back(stmt->cfg.preds, prev);
            }
        }

        switch (stmt->type) {
        case IR_JUMP:
            link_jmp(&stmt_map, stmt);
            break;

        case IR_COND:
            link_cond(&stmt_map, stmt);
            break;

        case IR_RET:
            link_ret(stmt);
            break;

        default:
            link_stmt(stmt);
            break;
        }
    }

    hashmap_destroy(&stmt_map);
}

void ir_cfg_build_fn(struct ir_fn_decl *decl)
{
    struct ir_node *body = decl->body;
    uint64_t        cfg_no = 0;

    link(decl);

    while (body) {
        bool new = 0;
        new |= body->cfg.preds.count == 0; /* Very beginning. */
        new |= body->cfg.preds.count >= 2; /* Branch. */
        new |= body->type == IR_JUMP;
        new |= body->type == IR_COND;

        body->cfg_block_no = cfg_no;

        if (new) {
            ++cfg_no;
        }

        body = body->next;
    }
}

void ir_cfg_build(struct ir_unit *unit)
{
    struct ir_node *it = unit->fn_decls;
    while (it) {
        ir_cfg_build_fn(it->ir);
        it = it->next;
    }
}

/* Name of function, which statement calls or takes address of. */
static const char *referenced_fn(struct ir_node *ir)
{
    if (ir->type == IR_FN_CALL) {
        return ((struct ir_fn_call *) ir->ir)->name;
    }
    if (ir->type == IR_STORE) {
        struct ir_node *body = ((struct ir_store *) ir->ir)->body;
        if (body->type == IR_FN_CALL) {
           return ((struct ir_fn_call *) body->ir)->name;
        }
        if (body->type == IR_ADDR) {
            return ((struct ir_addr *) body->ir)->name;
        }
    }
    return NULL;
}

static int64_t fn_decl_index(const char *name)
{
    vector_foreach(ir_fn_decls, i) {
        if (!strcmp(((struct ir_fn_decl *) vector_at(ir_fn_decls, i)->ir)->name, name)) {
            return (int64_t) i;
        }
    }
    return -1;
}

/* Function with internal linkage, which is not referenced, is not
   compiled, like unused static inline functions of headers, which
   may call functions not linked to the program. */
static void drop_unused_static_fns()
{
    uint64_t count = ir_fn_decls.count;
    bool    *used  = weak_calloc(count + 1, sizeof (bool));
    vector_t(uint64_t) work = {0};

    vector_foreach(ir_fn_decls, i) {
        struct ir_fn_decl     *decl = vector_at(ir_fn_decls, i)->ir;
        const struct sym_attr *attr = sym_attr_get(decl->name);
        if (!decl->is_static || (attr && attr->used)) {
            used[i] = 1;
            vector_push_back(work, i);
        }
    }

    /* Function, which has another name. */
    const char            *alias = NULL;
    const struct sym_attr *attr  = NULL;
    for (uint64_t i = 0; (attr = sym_attr_at(i, &alias)); ++i) {
        int64_t k = attr->alias[0] ? fn_decl_index(attr->alias) : -1;
        if (k >= 0 && !used[k]) {
            used[k] = 1;
            vector_push_back(work, (uint64_t) k);
        }
    }

    vector_foreach(ir_globals, i) {
        struct ir_global *g = vector_at(ir_globals, i);
        for (uint64_t r = 0; r < g->relocs_count; ++r) {
            int64_t k = fn_decl_index(g->relocs[r].sym);
            if (k >= 0 && !used[k]) {
                used[k] = 1;
                vector_push_back(work, (uint64_t) k);
            }
        }
    }

    while (work.count > 0) {
        uint64_t           i    = vector_back(work);
        struct ir_fn_decl *decl = vector_at(ir_fn_decls, i)->ir;

        vector_pop_back(work);
        for (struct ir_node *it = decl->body; it; it = it->next) {
            const char *name = referenced_fn(it);
            int64_t     k    = name ? fn_decl_index(name) : -1;
            if (k >= 0 && !used[k]) {
                used[k] = 1;
                vector_push_back(work, (uint64_t) k);
            }
        }
    }

    uint64_t kept = 0;
    vector_foreach(ir_fn_decls, i) {
        if (used[i]) {
            vector_at(ir_fn_decls, kept++) = vector_at(ir_fn_decls, i);
        }
    }
    ir_fn_decls.count = kept;

    vector_free(work);
    weak_free(used);
}

struct ir_unit ir_gen(struct ast_node *ast)
{
    reset_state();

    visit(ast);
    drop_unused_static_fns();

    vector_foreach(ir_fn_decls, i) {
        if (i >= ir_fn_decls.count - 1) {
            break;
        }

        struct ir_node *decl      = vector_at(ir_fn_decls, i);
        struct ir_node *decl_next = vector_at(ir_fn_decls, i + 1);

        decl->next = decl_next;
        vector_push_back(decl_next->cfg.preds, decl);
    }

    /* Linking and CFG construction is done by driver code. */
    struct ir_node *decls = vector_size(ir_fn_decls) == 0
        ? NULL
        : vector_at(ir_fn_decls, 0);

    vector_foreach(ir_fn_protos, i) {
        if (i + 1 < ir_fn_protos.count) {
            vector_at(ir_fn_protos, i)->next = vector_at(ir_fn_protos, i + 1);
        }
    }

    struct ir_global *globals = weak_calloc(ir_globals.count ? ir_globals.count : 1, sizeof (struct ir_global));
    vector_foreach(ir_globals, i)
        globals[i] = *vector_at(ir_globals, i);

    return (struct ir_unit) {
        .fn_decls      = decls,
        .fn_protos     = ir_fn_protos.count ? vector_at(ir_fn_protos, 0) : NULL,
        .globals       = globals,
        .globals_count = ir_globals.count
    };
}
