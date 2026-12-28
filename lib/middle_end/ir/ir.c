/* ir.c - Intermediate representation nodes.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/dom.h"
#include "middle_end/ir/ir.h"
#include "util/alloc.h"
#include "util/unreachable.h"
#include <assert.h>
#include <string.h>

/* Global state. -1 because of semantics of
   index incrementing. This should be done before
   instruction allocation. So it needed to have
   indexing from 0. */
static uint64_t ir_instr_idx = -1;

void ir_reset_state()
{
    ir_instr_idx = -1;
}

struct ir_node *ir_node_init(enum ir_type type, void *ir)
{
    struct ir_node *node = weak_calloc(1, sizeof (struct ir_node));
    node->type = type;
    node->instr_idx = ir_instr_idx;
    node->ir = ir;
    node->meta.block_depth = META_VALUE_UNKNOWN;
    node->meta.global_loop_idx = META_VALUE_UNKNOWN;
    node->cfg_block_no = 0;
    node->claimed_reg = IR_NO_CLAIMED_REG;
    return node;
}

struct ir_node *ir_alloca_init(enum data_type dt, uint16_t ptr_depth, uint64_t idx)
{
    struct ir_alloca *ir = weak_calloc(1, sizeof (struct ir_alloca));
    ir->dt = dt;
    ir->ptr_depth = ptr_depth;
    ir->idx = idx;
    ++ir_instr_idx;
    return ir_node_init(IR_ALLOCA, ir);
}

struct ir_node *ir_alloca_array_init(
    enum data_type  dt,
    uint64_t       *enclosure_lvls,
    uint64_t        enclosure_lvls_size,
    uint64_t         idx
) {
    struct ir_alloca_array *ir = weak_calloc(1, sizeof (struct ir_alloca_array));
    ir->dt = dt;
    ir->arity_size = enclosure_lvls_size;
    ir->idx = idx;
    memcpy(ir->arity, enclosure_lvls, enclosure_lvls_size * sizeof (uint64_t));
    ++ir_instr_idx;
    return ir_node_init(IR_ALLOCA_ARRAY, ir);
}

struct ir_node *ir_imm_bool_init(bool imm)
{
    struct ir_imm *ir = weak_calloc(1, sizeof (struct ir_imm));
    ir->imm.__bool = imm;
    ir->type = IMM_BOOL;
    return ir_node_init(IR_IMM, ir);
}

struct ir_node *ir_imm_char_init(char imm)
{
    struct ir_imm *ir = weak_calloc(1, sizeof (struct ir_imm));
    ir->imm.__char = imm;
    ir->type = IMM_CHAR;
    return ir_node_init(IR_IMM, ir);
}

struct ir_node *ir_imm_float_init(double imm)
{
    struct ir_imm *ir = weak_calloc(1, sizeof (struct ir_imm));
    ir->imm.__float = imm;
    ir->type = IMM_FLOAT;
    return ir_node_init(IR_IMM, ir);
}

struct ir_node *ir_imm_int_init(uint64_t imm)
{
    struct ir_imm *ir = weak_calloc(1, sizeof (struct ir_imm));
    ir->imm.__int = imm;
    ir->type = IMM_INT;
    return ir_node_init(IR_IMM, ir);
}

struct ir_node *ir_imm_long_init(int64_t imm)
{
    struct ir_imm *ir = weak_calloc(1, sizeof (struct ir_imm));
    ir->imm.__long = imm;
    ir->type = IMM_LONG;
    return ir_node_init(IR_IMM, ir);
}

struct ir_node *ir_addr_init(char *name)
{
    struct ir_addr *ir = weak_calloc(1, sizeof (struct ir_addr));
    ir->name = name;
    return ir_node_init(IR_ADDR, ir);
}

struct ir_node *ir_string_init(uint64_t len, char *imm)
{
    assert(imm);
    struct ir_string *ir = weak_calloc(1, sizeof (struct ir_string));
    ir->len = len;
    ir->imm = imm;
    return ir_node_init(IR_STRING, ir);
}

struct ir_node *ir_sym_init(uint64_t idx)
{
    struct ir_sym *ir = weak_calloc(1, sizeof (struct ir_sym));
    ir->deref = 0;
    ir->addr_of = 0;
    ir->idx = idx;
    ir->ssa_idx = UINT64_MAX;
    return ir_node_init(IR_SYM, ir);
}

struct ir_node *ir_sym_ptr_init(uint64_t idx)
{
    struct ir_sym *ir = weak_calloc(1, sizeof (struct ir_sym));
    ir->deref = 1;
    ir->idx = idx;
    ir->ssa_idx = UINT64_MAX;
    return ir_node_init(IR_SYM, ir);
}

struct ir_node *ir_store_init(struct ir_node *idx, struct ir_node *body)
{
    assert((
        idx->type == IR_SYM
    ) && (
        "Store instruction expects symbol or array access operator as target"
    ));
    struct ir_store *ir = weak_calloc(1, sizeof (struct ir_store));
    ir->idx = idx;
    ir->body = body;

    if (body->type != IR_FN_CALL)
        ++ir_instr_idx;

    struct ir_node *node = ir_node_init(IR_STORE, ir);

    if (body->type == IR_BIN) {
        struct ir_bin *bin = body->ir;
        bin->parent = node;
    }

    return node;
}

struct ir_node *ir_store_sym_init(uint64_t idx, struct ir_node *body)
{
    return ir_store_init(ir_sym_init(idx), body);
}

struct ir_node *ir_push_init(int reg, uint64_t sym_idx, bool is_float)
{
    struct ir_push *push = weak_calloc(1, sizeof (struct ir_push));
    struct ir_node *node = NULL;

    push->reg      = reg;
    push->sym_idx  = sym_idx;
    push->is_float = is_float;

    node              = ir_node_init(IR_PUSH, push);
    node->instr_idx   = IR_NO_INSTR_IDX;
    node->claimed_reg = reg;
    return node;
}

struct ir_node *ir_pop_init(int reg, uint64_t sym_idx, bool is_float)
{
    struct ir_pop  *pop  = weak_calloc(1, sizeof (struct ir_pop));
    struct ir_node *node = NULL;

    pop->reg      = reg;
    pop->sym_idx  = sym_idx;
    pop->is_float = is_float;

    node              = ir_node_init(IR_POP, pop);
    node->instr_idx   = IR_NO_INSTR_IDX;
    node->claimed_reg = reg;
    return node;
}

struct ir_node *ir_bin_init(enum token_type op, struct ir_node *lhs, struct ir_node *rhs)
{
    assert(((
        lhs->type == IR_SYM ||
        lhs->type == IR_IMM
    ) && (
        rhs->type == IR_SYM ||
        rhs->type == IR_IMM
    )) && (
        "Binary operation expects variable, immediate value or array access operator"
    ));
    struct ir_bin *ir = weak_calloc(1, sizeof (struct ir_bin));
    ir->op = op;
    ir->lhs = lhs;
    ir->rhs = rhs;
    return ir_node_init(IR_BIN, ir);
}

struct ir_node *ir_jump_init(uint64_t idx)
{
    struct ir_jump *ir = weak_calloc(1, sizeof (struct ir_jump));
    ir->idx = idx;
    ++ir_instr_idx;
    return ir_node_init(IR_JUMP, ir);
}

struct ir_node *ir_cond_init(struct ir_node *cond, uint64_t goto_label)
{
    assert(cond->type == IR_BIN && "Only binary instruction supported as condition body");
    struct ir_cond *ir = weak_calloc(1, sizeof (struct ir_cond));
    ir->cond = cond;
    ir->goto_label = goto_label;
    ++ir_instr_idx;
    return ir_node_init(IR_COND, ir);
}

struct ir_node *ir_ret_init(struct ir_node *body)
{
    if (body)
        assert((
            body->type == IR_SYM ||
            body->type == IR_IMM ||
            body->type == IR_BIN
        ) && (
            "Ret expects immediate value, variable or binary operation"
        ));
    struct ir_ret *ir = weak_calloc(1, sizeof (struct ir_ret));
    ir->body = body;
    ir->is_void = ir->body == NULL;
    /* Return operand is inline instruction. */
    ++ir_instr_idx;
    return ir_node_init(IR_RET, ir);
}

struct ir_node *ir_member_init(uint64_t idx, uint64_t field_idx)
{
    struct ir_member *ir = weak_calloc(1, sizeof (struct ir_member));
    ir->idx = idx;
    ir->field_idx = field_idx;
    return ir_node_init(IR_MEMBER, ir);
}

struct ir_node *ir_type_decl_init(const char *name, struct ir_node *decls)
{
    __weak_debug({
        struct ir_node *it = decls;
        while (it) {
            enum ir_type t = it->type;
            assert((
                t == IR_ALLOCA ||
                t == IR_TYPE_DECL
            ) && (
                "Primitive or compound type as type field expected"
            ));
            it = it->next;
        }
    })
    struct ir_type_decl *ir = weak_calloc(1, sizeof (struct ir_type_decl));
    ir->name = name;
    ir->decls = decls;
    return ir_node_init(IR_TYPE_DECL, ir);
}

struct ir_node *ir_fn_decl_init(
    enum data_type  ret_type,
    uint64_t        ptr_depth,
    char           *name,
    struct ir_node *args,
    struct ir_node *body
) {
    __weak_debug({
        struct ir_node *it = args;
        while (it) {
            enum ir_type t = it->type;
            assert((t == IR_ALLOCA) && (
                "Function expects alloca instruction as parameter"
            ));
            it = it->next;
        }
    })
    struct ir_fn_decl *ir = weak_calloc(1, sizeof (struct ir_fn_decl));
    ir->ret_type = ret_type;
    ir->ptr_depth = ptr_depth;
    ir->name = name;
    ir->args = args;
    ir->body = body;
    return ir_node_init(IR_FN_DECL, ir);
}

struct ir_node *ir_fn_call_init(char *name, struct ir_node *args)
{
    __weak_debug({
        struct ir_node *it = args;
        while (it) {
            enum ir_type t = it->type;
            assert((
                t == IR_IMM ||
                t == IR_SYM
            ) && (
                "Function call expects symbol or immediate as parameter"
            ));
            it = it->next;
        }
    })
    struct ir_fn_call *ir = weak_calloc(1, sizeof (struct ir_fn_call));
    ir->name = name;
    ir->args = args;
    ++ir_instr_idx;
    return ir_node_init(IR_FN_CALL, ir);
}

wur struct ir_node *ir_phi_init(
    uint64_t  sym_idx,
    uint64_t *preds,
    uint64_t  preds_count
) {
    struct ir_phi *ir = weak_calloc(1, sizeof (struct ir_phi));

    ir->sym_idx = sym_idx;
    ir->ssa_idx = IR_NO_SSA_IDX;
    ir->args_count = preds_count;
    ir->args       = weak_calloc(preds_count, sizeof (struct ir_phi_arg));

    for (uint64_t i = 0; i < preds_count; ++i) {
        ir->args[i].instr_idx = preds[i];
        ir->args[i].ssa_idx   = IR_NO_SSA_IDX;
    }

    ++ir_instr_idx;
    return ir_node_init(IR_PHI, ir);
}

static void ir_string_cleanup(struct ir_string *ir)
{
    weak_free(ir->imm);
}

static void ir_store_cleanup(struct ir_store *ir)
{
    ir_node_cleanup(ir->idx);
    ir_node_cleanup(ir->body);
}

static void ir_bin_cleanup(struct ir_bin *ir)
{
    ir_node_cleanup(ir->lhs);
    ir_node_cleanup(ir->rhs);
}

static void ir_cond_cleanup(struct ir_cond *ir)
{
    ir_node_cleanup(ir->cond);
}

static void ir_ret_cleanup(struct ir_ret *ir)
{
    if (ir->body) {
        ir_node_cleanup(ir->body);
    }
}

static void ir_type_decl_cleanup(struct ir_type_decl *ir)
{
    struct ir_node *it = ir->decls;
    while (it) {
        struct ir_node *next = it->next;
        ir_node_cleanup(it);
        it = next;
    }
}

static void ir_fn_decl_cleanup(struct ir_fn_decl *ir)
{
    struct ir_node *it = ir->args;
    while (it) {
        struct ir_node *next = it->next;
        ir_node_cleanup(it);
        it = next;
    }

    it = ir->body;
    while (it) {
        struct ir_node *next = it->next;
        ir_node_cleanup(it);
        it = next;
    }

    weak_free(ir->name);
}
static void ir_fn_call_cleanup(struct ir_fn_call *ir)
{
    struct ir_node *it = ir->args;
    while (it) {
        struct ir_node *next = it->next;
        ir_node_cleanup(it);
        it = next;
    }

    weak_free(ir->name);
}

void ir_node_cleanup(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_ALLOCA:
    case IR_ALLOCA_ARRAY:
    case IR_IMM:
    case IR_SYM:
    case IR_JUMP:
    case IR_PUSH:
    case IR_POP:
    case IR_MEMBER: /* Fall through. */
        /* Nothing to clean except ir->ir itself. */
        break;
    case IR_STRING:
        ir_string_cleanup(ir->ir); break;
    case IR_STORE:
        ir_store_cleanup(ir->ir); break;
    case IR_BIN:
        ir_bin_cleanup(ir->ir); break;
    case IR_COND:
        ir_cond_cleanup(ir->ir); break;
    case IR_RET:
        ir_ret_cleanup(ir->ir); break;
    case IR_TYPE_DECL:
        ir_type_decl_cleanup(ir->ir); break;
    case IR_FN_DECL:
        ir_fn_decl_cleanup(ir->ir); break;
    case IR_FN_CALL:
        ir_fn_call_cleanup(ir->ir); break;
    case IR_PHI:
        weak_free(((struct ir_phi *) ir->ir)->args); break;
    case IR_ADDR:
        weak_free(((struct ir_addr *) ir->ir)->name); break;
    default:
        weak_unreachable("Unknown IR type (numeric: %d).", ir->type);
    }

    if (ir->idom_back.count > 0 || ir->idom) {
        ir_dominator_tree_changed();
    }
    vector_clear(ir->idom_back);
    vector_clear(ir->ddg_stmts);
    vector_clear(ir->jump_refs);
    vector_clear(ir->df);
    weak_free(ir->ir);
    weak_free(ir);
}

void ir_unit_cleanup(struct ir_unit *ir)
{
    struct ir_node *it = ir->fn_decls;

    while (it) {
        struct ir_node *next = it->next;
        ir_node_cleanup(it);
        it = next;
    }

    it = ir->fn_protos;

    while (it) {
        struct ir_node *next = it->next;
        ir_node_cleanup(it);
        it = next;
    }

    for (uint64_t i = 0; i < ir->globals_count; ++i) {
        struct ir_global *g = &ir->globals[i];
        for (uint64_t j = 0; j < g->relocs_count; ++j) {
            weak_free(g->relocs[j].sym);
        }
        weak_free(g->relocs);
        weak_free(g->data);
        weak_free(g->name);
    }
    weak_free(ir->globals);
    ir->globals = NULL;
    ir->globals_count = 0;
}
