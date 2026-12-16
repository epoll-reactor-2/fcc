/* arith.c - Arithmetic optimizations.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/opt/opt.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/type.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "util/hashmap.h"

/* Key:   symbol index of an `int` variable.
   Value: unused. */
static hashmap_t ints;

static void ints_add(struct ir_node *ir)
{
    if (ir->type != IR_ALLOCA)
        return;

    struct ir_alloca *alloca = ir->ir;

    if (alloca->dt == D_T_INT && alloca->ptr_depth == 0)
        hashmap_put(&ints, alloca->idx, 1);
}

static void ints_collect(struct ir_fn_decl *decl)
{
    hashmap_reset(&ints, 256);

    for (struct ir_node *it = decl->args; it; it = it->next)
        ints_add(it);

    for (struct ir_node *it = decl->body; it; it = it->next)
        ints_add(it);
}

/* Identities below hold for integers only (e.g. x * 0 is not 0 for
   a NaN, and float has no shifts), so other operands are left as is. */
static bool int_sym(struct ir_node *ir)
{
    if (ir->type != IR_SYM)
        return 0;

    struct ir_sym *sym = ir->ir;

    return !sym->deref && !sym->addr_of && hashmap_has(&ints, sym->idx);
}

static bool int_imm(struct ir_node *ir, int32_t value)
{
    if (ir->type != IR_IMM)
        return 0;

    struct ir_imm *imm = ir->ir;

    return imm->type == IMM_INT && imm->imm.__int == value;
}

static bool int_imm_pow2(struct ir_node *ir, int32_t *shift)
{
    if (ir->type != IR_IMM)
        return 0;

    struct ir_imm *imm = ir->ir;
    int32_t        x   = imm->imm.__int;

    /* 1 is handled by x * 1 = x. */
    if (imm->type != IMM_INT || x <= 1 || (x & (x - 1)) != 0)
        return 0;

    *shift = __builtin_ctz((uint32_t) x);
    return 1;
}

static bool same_value(struct ir_node *l, struct ir_node *r)
{
    struct ir_sym *ls = l->ir;
    struct ir_sym *rs = r->ir;

    return ls->idx == rs->idx && ls->ssa_idx == rs->ssa_idx;
}

static struct ir_node *new_int(int32_t value)
{
    struct ir_node *node = ir_imm_int_init(value);
    struct ir_imm  *imm  = node->ir;

    /* The type pass may already be done. */
    imm->type_info.dt    = D_T_INT;
    imm->type_info.bytes = ir_type_size(D_T_INT);

    return node;
}

/* Replace the binary operator in `*slot` with `with`, which is either
   a fresh node or one of the operands of the operator. An operand is
   taken over as it is, keeping its SSA version and attributes. */
static void replace(struct ir_node **slot, struct ir_node *with)
{
    struct ir_bin  *bin  = (*slot)->ir;
    struct ir_node *node = *slot;

    if (bin->lhs == with) bin->lhs = new_int(0);
    if (bin->rhs == with) bin->rhs = new_int(0);

    with->instr_idx = node->instr_idx;

    ir_node_cleanup(node);
    *slot = with;
}

static void arith_bin(struct ir_node **slot)
{
    struct ir_bin  *bin   = (*slot)->ir;
    struct ir_node *l     = bin->lhs;
    struct ir_node *r     = bin->rhs;
    bool            l_sym = int_sym(l);
    bool            r_sym = int_sym(r);
    int32_t         shift = 0;

    switch (bin->op) {
    case TOK_MINUS:
        /* x - x = 0 */
        if (l_sym && r_sym && same_value(l, r))
            return replace(slot, new_int(0));
        /* x - 0 = x */
        if (l_sym && int_imm(r, 0))
            return replace(slot, l);
        break;

    case TOK_PLUS:
    case TOK_BIT_OR:
    case TOK_XOR:
        /* x + 0 = 0 + x = x, the same for | and ^ */
        if (l_sym && int_imm(r, 0))
            return replace(slot, l);
        if (r_sym && int_imm(l, 0))
            return replace(slot, r);
        /* x ^ x = 0 */
        if (bin->op == TOK_XOR && l_sym && r_sym && same_value(l, r))
            return replace(slot, new_int(0));
        break;

    case TOK_STAR:
        /* x * 0 = 0 * x = 0 */
        if ((l_sym && int_imm(r, 0)) || (r_sym && int_imm(l, 0)))
            return replace(slot, new_int(0));
        /* x * 1 = 1 * x = x */
        if (l_sym && int_imm(r, 1))
            return replace(slot, l);
        if (r_sym && int_imm(l, 1))
            return replace(slot, r);
        /* x * 2^n = 2^n * x = x << n */
        if (l_sym && int_imm_pow2(r, &shift)) {
            bin->op = TOK_SHL;
            ((struct ir_imm *) r->ir)->imm.__int = shift;
            return;
        }
        if (r_sym && int_imm_pow2(l, &shift)) {
            bin->op  = TOK_SHL;
            bin->lhs = r;
            bin->rhs = l;
            ((struct ir_imm *) l->ir)->imm.__int = shift;
            return;
        }
        break;

    case TOK_SLASH:
        /* x / 1 = x */
        if (l_sym && int_imm(r, 1))
            return replace(slot, l);
        break;

    case TOK_BIT_AND:
        /* x & 0 = 0 & x = 0 */
        if ((l_sym && int_imm(r, 0)) || (r_sym && int_imm(l, 0)))
            return replace(slot, new_int(0));
        /* x & x = x */
        if (l_sym && r_sym && same_value(l, r))
            return replace(slot, l);
        break;

    case TOK_SHL:
    case TOK_SHR:
        /* x << 0 = x >> 0 = x */
        if (l_sym && int_imm(r, 0))
            return replace(slot, l);
        break;

    default:
        break;
    }
}

static void arith_expr(struct ir_node **slot)
{
    if (*slot && (*slot)->type == IR_BIN)
        arith_bin(slot);
}

static void arith_stmt(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_STORE:
        arith_expr(&((struct ir_store *) ir->ir)->body);
        break;
    case IR_RET:
        arith_expr(&((struct ir_ret *) ir->ir)->body);
        break;
    default:
        /* Conditions require binary operator as operand. */
        break;
    }
}

static void ir_opt_arith_fn_decl(struct ir_fn_decl *decl)
{
    ints_collect(decl);

    for (struct ir_node *it = decl->body; it; it = it->next)
        arith_stmt(it);
}

void ir_opt_arith(struct ir_unit *ir)
{
    struct ir_node *it = ir->fn_decls;
    while (it) {
        ir_opt_arith_fn_decl(it->ir);
        it = it->next;
    }

    hashmap_destroy(&ints);
}
