/* gen.c - IR generator.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/gen.h"
#include "front_end/ast/ast.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/storage.h"
#include "util/crc32.h"
#include "util/hashmap.h"
#include "util/unreachable.h"
#include "util/vector.h"
#include <assert.h>
#include <string.h>

/* Total list of functions. */
static ir_vector_t        ir_fn_decls;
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
static struct type        ir_type_map[65536];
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
static ir_vector_t        ir_continue_stack;
/* Source line of the AST node being visited. */
static uint16_t           ir_line_no;
/* Set when value of the expression being visited is not
   used, as in expression statement `i++;`. */
static bool               ir_value_discarded;

static void store_return_type(const char *name, enum data_type dt)
{
    hashmap_put(&ir_fn_return_types, crc32_string(name), (uint64_t) dt);
}

static enum data_type load_return_type(const char *name)
{
    bool ok = 0;
    uint64_t name_hash = crc32_string(name);
    uint64_t got = hashmap_get(&ir_fn_return_types, name_hash, &ok);
    if (!ok)
        weak_unreachable("Cannot get return type for function `%s`", name);

    return (enum data_type) got;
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

static void reset_fn_state()
{
    ir_storage_init();

    memset(ir_type_map, 0, sizeof (ir_type_map));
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
}

static void reset_state()
{
    reset_fn_state();

    vector_free(ir_fn_decls);
    if (ir_fn_return_types.buckets)
        hashmap_destroy(&ir_fn_return_types);

    hashmap_init(&ir_fn_return_types, 32);
    ir_line_no = 0;
}

static void visit(struct ast_node *ast);

/* Expression, whose value is not used. */
static void visit_discarded(struct ast_node *ast)
{
    ir_value_discarded = 1;
    visit(ast);
    ir_value_discarded = 0;
}

/* Primitives. They are not pushed to ir_stmts, because
   they are immediate values. */
#define __visit_primitive(lo, hi) \
static void visit_##lo(struct ast_##lo *ast) \
{ \
    ir_last = ir_imm_##lo##_init(ast->value); \
    ir_last_type = D_T_##hi; \
}
__visit_primitive(bool,  BOOL )
__visit_primitive(char,  CHAR )
__visit_primitive(float, FLOAT)
__visit_primitive(int,   INT  )
#undef __visit_primitive

static void visit_string(struct ast_string *ast)
{
    /* ast->value is allocated in AST also. We duplicate to do not
       be dependent on AST cleanup. */
    ir_last = ir_string_init(ast->len, strdup(ast->value));
    ir_last_type = D_T_STRING;
}

static void visit_cast(struct ast_implicit_cast *ast)
{
    visit(ast->body);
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

static void emit_assign(struct ast_binary *ast)
{
    visit(ast->lhs);
    struct ir_node *lhs = ir_last;
    visit(ast->rhs);
    struct ir_node *rhs = ir_last;

    ir_last = ir_store_init(lhs, rhs);
    insert_last();
    /* Value of assignment is the assigned variable. */
    ir_last = sym_reload(lhs);
}

static bool logical(enum token_type t)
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

static void emit_bin(struct ast_binary *ast, enum token_type op)
{
    ir_last = ir_alloca_init(D_T_UNKNOWN, /*ptr_depth=*/0, ir_var_idx++);
    struct ir_alloca *alloca = ir_last->ir;
    uint64_t alloca_idx = alloca->idx;

    insert_last();

    visit(ast->lhs);
    struct ir_node *lhs = ir_last;
    visit(ast->rhs);
    struct ir_node *rhs = ir_last;

    if (logical(op)) {
        alloca->dt = D_T_INT; /* Or bool. */
        ir_last_type = D_T_INT;
    } else
        alloca->dt = ir_last_type;

    ir_last = ir_store_sym_init(
        alloca_idx,
        ir_bin_init(op, lhs, rhs)
    );
    insert_last();
    ir_last = ir_sym_init(alloca_idx);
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

static void visit_binary(struct ast_binary *ast)
{
    /* Symbol. */
    switch (ast->op) {
    case TOK_ASSIGN:
        emit_assign(ast);
        break;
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
        emit_assign_arith(ast, ast->op);
        break;
    default:
        emit_bin(ast, ast->op);
        break;
    }
}

static void visit_break(unused struct ast_break *ast)
{
    struct ir_node *ir = ir_jump_init(/* Not used for now. */-1);
    vector_push_back(ir_break_stack, ir);
    insert(ir);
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
    switch (ir_last_type) {
    case D_T_INT:   return ir_imm_int_init(0);
    case D_T_FLOAT: return ir_imm_float_init(0.0);
    case D_T_CHAR:  return ir_imm_char_init(0);
    case D_T_BOOL:  return ir_imm_bool_init(0);
    default:
        weak_unreachable("Unknown data type (numeric: %d)", ir_last_type);
    }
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

    ir_meta_is_loop = 1;
    if (ast->init) visit_discarded(ast->init);
    ir_meta_is_loop = 0;

    /* Body starts with condition that is checked on each
      iteration. */
    uint64_t         next_iter_jump_idx = 0;
    uint64_t         breaks_mark        = ir_break_stack.count;
    uint64_t         continues_mark     = ir_continue_stack.count;
    struct ir_node *cond                = NULL;
    struct ir_node *exit_jmp            = NULL;
    struct ir_jump *exit_jmp_ptr        = NULL;
    struct ir_node *body_start          = NULL;

    if (ir_block_depth == 0)
        ++ir_loop_idx;

    ++ir_block_depth;
    /* Condition is optional. */
    if (ast->condition) {
        next_iter_jump_idx       = ir_last->instr_idx + 1;
        visit(ast->condition);
        struct ir_node *cond_bin = ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate());
        cond                     = ir_cond_init(cond_bin, /* Not used for now. */-1);
        exit_jmp                 = ir_jump_init(/* Not used for now. */-1);
        exit_jmp_ptr             = exit_jmp->ir;
        struct ir_cond *cond_ptr = cond->ir;

        insert(cond);
        insert(exit_jmp);

        cond_ptr->goto_label = ir_last->instr_idx + 1;
    } else {
        next_iter_jump_idx = ir_last->instr_idx + 1;
    }

    body_start = ir_last;
    visit(ast->body);
    if (body_start != ir_last)
        body_start = body_start->next;
    else
        body_start = NULL;

    /* The increment, or the jump to the condition if there is none. */
    resolve_loop_jumps(&ir_continue_stack, continues_mark, next_instr_idx());

    /* Increment is optional. */
    ir_meta_is_loop = 1;
    if (ast->increment) visit_discarded(ast->increment);
    ir_meta_is_loop = 0;

    ir_last = ir_jump_init(next_iter_jump_idx);

    if (ast->condition)
        exit_jmp_ptr->idx = ir_last->instr_idx + 1;

    insert_last();
    --ir_block_depth;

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

    if (ir_block_depth == 0)
        ++ir_loop_idx;

    ++ir_block_depth;
    ir_meta_is_loop = 1;
    visit(ast->cond);
    ir_meta_is_loop = 0;

    struct ir_node *cond_bin      = ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate());
    struct ir_node *cond          = ir_cond_init(cond_bin, /*Not used for now.*/-1);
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

    if (ir_block_depth == 0)
        ++ir_loop_idx;

    ++ir_block_depth;
    visit(ast->body);

    resolve_loop_jumps(&ir_continue_stack, continues_mark, next_instr_idx());

    ir_meta_is_loop = 1;
    visit(ast->condition);
    ir_meta_is_loop = 0;

    struct ir_node *cond = ir_cond_init(
        ir_bin_init(
            TOK_NEQ,
            ir_last,
            zero_cond_immediate()
        ),
        stmt_begin
    );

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
    visit(ast->condition);
    assert((
        ir_last->type == IR_IMM ||
        ir_last->type == IR_SYM
    ) && ("Immediate value or symbol required."));

    /* Condition always looks like comparison with 0.

       Possible cases:
                          v Binary operation result.
       - if (1 + 1) -> if sym neq $0 goto ...
       - if (1    ) -> if imm neq $0 goto ...
       - if (var  ) -> if sym neq $0 goto ... */

    ir_last = ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate());

    struct ir_node *cond         = ir_cond_init(ir_last, /*Not used for now.*/-1);
    struct ir_cond *cond_ptr     = cond->ir;
    struct ir_node *exit_jmp     = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *exit_jmp_ptr = exit_jmp->ir;

    /* Body starts after exit jump. */
    cond_ptr->goto_label = exit_jmp->instr_idx + 1;
    insert(cond);
    insert(exit_jmp);

    struct ir_node *initial_stmt = ir_last;

    visit(ast->body);
    --ir_block_depth;

    initial_stmt = initial_stmt->next;

    /* Even with code like
       void f() { if (x) { f(); } }
       this will make us to jump to the `ret`
       instruction, which terminates each (regardless
       on the return type) function. */
    exit_jmp_ptr->idx = ir_last->instr_idx + 1;

    if (!ast->else_body) return;
    ++ir_block_depth;
    struct ir_node *else_jmp = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *else_jmp_ptr = else_jmp->ir;
    /* Index of this jump will be changed through pointer. */
    insert(else_jmp);

    initial_stmt = ir_last;

    /* Jump over the `then` statement to `else`. */
    exit_jmp_ptr->idx = ir_last->instr_idx + 1; /* +1 jump statement. */
    visit(ast->else_body);
    /* `then` part ends with jump over `else` part. */
    else_jmp_ptr->idx = ir_last->instr_idx + 1;

    initial_stmt = initial_stmt->next;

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
    visit(ast->condition);

    struct ir_node *cond         = ir_cond_init(
        ir_bin_init(TOK_NEQ, ir_last, zero_cond_immediate()),
        /*Not used for now.*/-1
    );
    struct ir_cond *cond_ptr     = cond->ir;
    struct ir_node *else_jmp     = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *else_jmp_ptr = else_jmp->ir;

    cond_ptr->goto_label = else_jmp->instr_idx + 1;
    insert(cond);
    insert(else_jmp);

    visit(ast->lhs);
    alloca->dt = ir_last_type;
    if (ir_last->type == IR_SYM)
        alloca->ptr_depth = ir_type_map[((struct ir_sym *) ir_last->ir)->idx].ptr_depth;
    ir_last = ir_store_sym_init(idx, ir_last);
    insert_last();

    struct ir_node *end_jmp     = ir_jump_init(/*Not used for now.*/-1);
    struct ir_jump *end_jmp_ptr = end_jmp->ir;
    insert(end_jmp);

    else_jmp_ptr->idx = end_jmp->instr_idx + 1;

    visit(ast->rhs);
    ir_last = ir_store_sym_init(idx, ir_last);
    insert_last();

    end_jmp_ptr->idx = ir_last->instr_idx + 1;
    --ir_block_depth;

    ir_type_map[idx].dt = alloca->dt;
    ir_type_map[idx].ptr_depth = alloca->ptr_depth;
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

    if (!dispatch && cases->size > 0)
        weak_unreachable("Something funny happened.");

    visit(ast->condition);
    struct ir_node *value = ir_last;

    ir_last = ir_alloca_init(ir_last_type, /*ptr_depth=*/0, idx);
    ir_type_map[idx].dt = ir_last_type;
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

        struct ast_int *v = label->value->ast;
        dispatch[i] = ir_cond_init(
            ir_bin_init(TOK_EQ, ir_sym_init(idx), ir_imm_int_init(v->value)),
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

        if (label == dflt)
            dflt_jmp_ptr->idx = begin;
        else
            ((struct ir_cond *) dispatch[i]->ir)->goto_label = begin;

        visit(label->body);
    }
    --ir_block_depth;

    uint64_t end = next_instr_idx();

    if (!dflt)
        dflt_jmp_ptr->idx = end;

    resolve_loop_jumps(&ir_break_stack, breaks_mark, end);
}

static void visit_ret(struct ast_ret *ast)
{
    memset(&ir_last, 0, sizeof (ir_last));
    if (ast->op) {
        visit(ast->op);
    }
    ir_last = ir_ret_init(ir_last);
    insert_last();
}

static void visit_sym(struct ast_sym *ast)
{
    uint64_t idx = ir_storage_get(ast->value)->sym_idx;
    ir_last = ir_sym_init(idx);
    ir_last_type = ir_type_map[idx].dt;
}

really_inline static void visit_unary_arith(enum token_type op, bool postfix)
{
    struct ir_node *sym_node = ir_last;
    struct ir_sym  *sym      = ir_last->ir;
    enum data_type  dt       = ir_last_type;
    uint64_t        old      = 0;

    /* Value of x++ is x before increment. */
    if (postfix) {
        old = ir_var_idx++;
        ir_last = ir_alloca_init(dt, ir_type_map[sym->idx].ptr_depth, old);
        ir_type_map[old] = ir_type_map[sym->idx];
        insert_last();
        ir_last = ir_store_sym_init(old, sym_reload(sym_node));
        insert_last();
    }

    ir_last = ir_bin_init(
        op == TOK_INC
            ? TOK_PLUS
            : TOK_MINUS, sym_node, ir_imm_int_init(1)
    );
    /* (*ptr)++, arr[i]++ store to the pointed memory. */
    ir_last = sym->deref
        ? ir_store_init(sym_reload(sym_node), ir_last)
        : ir_store_sym_init(sym->idx, ir_last);
    insert_last();

    if (postfix)
        ir_last = ir_sym_init(old);
    else
        ir_last = sym->deref ? sym_reload(sym_node) : ir_sym_init(sym->idx);
    ir_last_type = dt;
}

really_inline static void visit_unary_pointer(enum token_type op, bool immediate)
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
        uint64_t next_idx = ir_var_idx++;
        ir_last = ir_alloca_init(
            ir_type_map[sym->idx].dt,
            ir_type_map[sym->idx].ptr_depth > 0,
            next_idx
        );
        insert_last();
        ir_last = ir_store_sym_init(next_idx, sym_node);
        insert_last();
        ir_last = ir_sym_init(next_idx);
    }

    struct ir_sym *new_s = ir_last->ir;
    ir_type_map[new_s->idx] = ir_type_map[sym->idx];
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
    uint64_t        idx     = ir_var_idx++;
    struct ir_node *bin     = NULL;

    switch (op) {
    case TOK_MINUS:
        bin = ir_bin_init(TOK_MINUS, zero_cond_immediate(), operand);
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

    ir_last = ir_alloca_init(dt, /*ptr_depth=*/0, idx);
    ir_type_map[idx].dt = dt;
    insert_last();

    ir_last = ir_store_sym_init(idx, bin);
    insert_last();

    ir_last = ir_sym_init(idx);
    ir_last_type = dt;
}

static void visit_unary(struct ast_unary *ast, bool postfix, bool discarded)
{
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
        visit_unary_arith(op, postfix && !discarded);
        break;
    /* Pointer operations. */
    case TOK_STAR:    /* * */
    case TOK_BIT_AND: /* & */
        if (op == TOK_BIT_AND && ast->operand->type == AST_ARRAY_ACCESS)
            ((struct ir_sym *) ir_last->ir)->deref = 0;
        else
            visit_unary_pointer(op, ast->operand->type == AST_SYMBOL);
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
    ir_type_map[next_idx].dt = ast->dt;
    ir_type_map[next_idx].ptr_depth = ast->ptr_depth;

    /* Used as function argument or as function body statement. */
    insert_last();
    ir_storage_push(ast->name, next_idx, ast->dt, ast->ptr_depth, ir_last);

    if (ast->body) {
        visit(ast->body);
        ir_last = ir_store_sym_init(next_idx, ir_last);
        insert_last();
    }
}

static void emit_var_string(struct ast_var_decl *ast)
{
    struct ast_string *string   = ast->body->ast;
    uint64_t           next_idx = ir_var_idx++;
    uint64_t           mem_siz  = string->len + 1; /* We add '\0'. */

    ir_last = ir_alloca_array_init(D_T_CHAR, &mem_siz, 1, next_idx);
    insert_last();
    ir_storage_push(ast->name, next_idx, ast->dt, ast->ptr_depth, ir_last);

    visit(ast->body);
    ir_last = ir_store_init(ir_sym_init(next_idx), ir_last);
    insert_last();
}

static void visit_var_decl(struct ast_var_decl *ast)
{
    bool string = 1;
    string &= ast->ptr_depth == 1;
    string &= ast->dt == D_T_CHAR;
    string &= ast->body && ast->body->type == AST_STRING;

    if (string)
        emit_var_string(ast);
    else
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

    uint64_t             next_idx  = ir_var_idx++;
    struct ast_compound *enclosure = ast->arity->ast;

    assert(enclosure->size <= 16 && "Maximum array depth limited to 16.");

    uint64_t *lvls = alloca(enclosure->size * sizeof (uint64_t));
    if (!lvls)
        weak_unreachable("Something funny happened.");

    for (uint64_t i = 0; i < enclosure->size; ++i) {
        struct ast_int *num = enclosure->stmts[i]->ast;
        lvls[i] = num->value;
    }

    ir_last = ir_alloca_array_init(ast->dt, lvls, enclosure->size, next_idx);
    insert_last();

    ir_storage_push(ast->name, next_idx, ast->dt, ast->ptr_depth, ir_last);
}

static void visit_array_access(struct ast_array_access *ast)
{
    /* First just assume one-dimensional array.
       Next extend to multi-dimensional. */

    struct ir_storage_record *record  = ir_storage_get(ast->name);
    struct ast_compound      *indices = ast->indices->ast;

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
            ir_type_map[off_idx].dt = D_T_INT;
            insert_last();
            ir_last = ir_store_sym_init(
                off_idx,
                ir_bin_init(TOK_STAR, idx, ir_imm_int_init(elem_size))
            );
            insert_last();
            idx = ir_sym_init(off_idx);
        }

        uint64_t next_idx = ir_var_idx++;

        ir_last = ir_alloca_init(record->dt, /*ptr=*/1, next_idx);
        ir_type_map[next_idx].dt = record->dt;
        ir_type_map[next_idx].ptr_depth = record->ptr_depth;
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
    }
}

static void visit_member(unused struct ast_member *ast)
{}

static void visit_compound(struct ast_compound *ast)
{
    for (uint64_t i = 0; i < ast->size; ++i) {
        struct ast_node *s = ast->stmts[i];
        if (s->type == AST_FUNCTION_CALL) {
            ir_is_global_scope = 1;
            visit(s);
            ir_is_global_scope = 0;
        } else {
            visit_discarded(s);
        }
    }
}

static bool has_jump_to(struct ir_node *it, uint64_t idx)
{
    for (; it; it = it->next) {
        if (it->type == IR_JUMP && ((struct ir_jump *) it->ir)->idx == idx)
            return 1;
        if (it->type == IR_COND && ((struct ir_cond *) it->ir)->goto_label == idx)
            return 1;
    }
    return 0;
}

static void visit_fn_decl(struct ast_fn_decl *decl)
{
    /* Prototype. Only return type is needed for calls,
       which can precede function definition. */
    if (!decl->body) {
        store_return_type(decl->name, decl->data_type);
        return;
    }

    reset_fn_state();

    visit(decl->args);
    struct ir_node *args = ir_first;

    ir_first = NULL;
    ir_last = NULL;
    ir_prev = NULL;
    ir_save_first = 1;

    ir_reset_state();

    store_return_type(decl->name, decl->data_type);

    visit(decl->body);
    if (decl->data_type == D_T_VOID) {
        insert(ir_ret_init(NULL));
    } else if (has_jump_to(ir_first, next_instr_idx())) {
        /* Jump past the last statement, like in

             int f(int x) { if (x) { return 1; } else { return 2; } }

           needs statement to land. Flowing off the end of non-void
           function is undefined behavior, so zero is returned. */
        switch (decl->data_type) {
        case D_T_INT:
        case D_T_FLOAT:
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

    vector_push_back(
        ir_fn_decls,
        fn_decl
    );

    ir_storage_reset();
}

static void visit_fn_call(struct ast_fn_call *ast)
{
    struct ast_compound *args_ast   = ast->args->ast;
    struct ir_node      *args       = NULL;
    struct ir_node      *args_start = NULL;

    for (uint64_t i = 0; i < args_ast->size; ++i) {
        visit(args_ast->stmts[i]);

        if (args == NULL) {
            args = ir_last;
            args_start = args;
        } else {
            args->next = ir_last;
            args = args->next;
        }
    }

    enum data_type ret_dt = load_return_type(ast->name);
    /* Duplicate to not be depended on AST string values (after free). */
    char *fcall_name = strdup(ast->name);

    if (ir_is_global_scope) {
        ir_last = ir_fn_call_init(fcall_name, args_start);
        insert(ir_last);
    } else {
        uint64_t next_idx = ir_var_idx++;
        ir_last = ir_alloca_init(ret_dt, /*ptr=*/0, next_idx);
        ir_type_map[next_idx].dt = ret_dt;
        insert_last();

        ir_last = ir_fn_call_init(fcall_name, args_start);
        ir_last = ir_store_sym_init(next_idx, ir_last);
        insert_last();
        ir_last = ir_sym_init(next_idx);
    }

    ir_last_type = ret_dt;
}

static void visit(struct ast_node *ast)
{
    assert(ast);

    uint16_t parent_line = ir_line_no;
    if (ast->line_no)
        ir_line_no = ast->line_no;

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
    case AST_VAR_DECL:        visit_var_decl(ptr); break;
    case AST_ARRAY_DECL:      visit_array_decl(ptr); break;
    case AST_STRUCT_DECL:     visit_struct_decl(ptr); break;
    case AST_BREAK_STMT:      visit_break(ptr); break;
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

    ir_vector_t *prevs = &jump->target->cfg.preds;
    vector_push_back(stmt->cfg.succs, jump->target);
    vector_push_back(*prevs, stmt);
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

    vector_push_back(stmt->cfg.succs, cond->target);
    vector_push_back(stmt->cfg.succs, stmt->next);

    ir_vector_t *prevs = &cond->target->cfg.preds;
    vector_push_back(*prevs, stmt);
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

    for (it = decl->body; it; it = it->next)
        hashmap_put(&old_map, it->instr_idx, (uint64_t) it);

    for (it = decl->body; it; it = it->next) {
        if (it->type == IR_JUMP) {
            struct ir_jump *jump = it->ir;
            if (!jump->target)
                jump->target = link_target(&old_map, jump->idx);
        }

        if (it->type == IR_COND) {
            struct ir_cond *cond = it->ir;
            if (!cond->target)
                cond->target = link_target(&old_map, cond->goto_label);
        }
    }

    for (it = decl->body; it; it = it->next)
        it->instr_idx = idx++;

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

            if (prev->type != IR_JUMP)
                vector_push_back(stmt->cfg.preds, prev);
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

void ir_cfg_build(struct ir_unit *unit)
{
    struct ir_node *it = unit->fn_decls;
    while (it) {
        struct ir_fn_decl *decl = it->ir;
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

            if (new)
                ++cfg_no;

            body = body->next;
        }

        it = it->next;
    }
}

struct ir_unit ir_gen(struct ast_node *ast)
{
    reset_state();

    visit(ast);

    vector_foreach(ir_fn_decls, i) {
        if (i >= ir_fn_decls.count - 1)
            break;

        struct ir_node *decl      = vector_at(ir_fn_decls, i);
        struct ir_node *decl_next = vector_at(ir_fn_decls, i + 1);

        decl->next = decl_next;
        vector_push_back(decl_next->cfg.preds, decl);
    }

    /* Linking and CFG construction is done by driver code. */

    // struct ir_node *decls = vector_at(ir_fn_decls, 0);
    struct ir_node *decls = vector_size(ir_fn_decls) == 0
        ? NULL
        : vector_at(ir_fn_decls, 0);

    return (struct ir_unit) {
        .fn_decls = decls
    };
}
