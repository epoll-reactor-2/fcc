/* emit.c - Code generator.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "back_end/emit.h"
#include "back_end/back_end.h"

/*** Temporary ***/
#include "back_end/risc_v.h"
/***           ***/

#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_dump.h"
#include "util/compiler.h"
#include "util/hashmap.h"
#include "util/crc32.h"
#include "util/unreachable.h"
#include "util/vector.h"
#include <stdbool.h>
#include <string.h>
#include <asm-generic/unistd.h>

/**********************************************
 * Layout                                     *
 **********************************************/

/* Expression temporaries live in callee-saved registers, so a
   function call in the middle of an expression cannot destroy
   a partially computed value. The whole pool is spilled in the
   function prologue and reloaded in the epilogue. */
static const int reg_pool[] = {
    risc_v_reg_s1,  risc_v_reg_s2,  risc_v_reg_s3,
    risc_v_reg_s4,  risc_v_reg_s5,  risc_v_reg_s6,
    risc_v_reg_s7,  risc_v_reg_s8,  risc_v_reg_s9,
    risc_v_reg_s10, risc_v_reg_s11
};

/* Same, for single precision floating point temporaries. */
static const int freg_pool[] = {
    risc_v_reg_fs1,  risc_v_reg_fs2,  risc_v_reg_fs3,
    risc_v_reg_fs4,  risc_v_reg_fs5,  risc_v_reg_fs6,
    risc_v_reg_fs7,  risc_v_reg_fs8,  risc_v_reg_fs9,
    risc_v_reg_fs10, risc_v_reg_fs11
};

#define REG_POOL_SIZE  ((int) __weak_array_size(reg_pool))
#define FREG_POOL_SIZE ((int) __weak_array_size(freg_pool))
/* Stack area reserved to spill `reg_pool` and `freg_pool`. */
#define SAVE_BYTES     ((REG_POOL_SIZE + FREG_POOL_SIZE) * 8)
#define FSAVE_OFF      (REG_POOL_SIZE * 8)
/* Variables start right after the spill area. */
#define LOCALS_OFF     SAVE_BYTES

/* Scratch integer register, used to materialize floating point
   immediates. Never holds a value across instructions. */
#define SCRATCH_REG    risc_v_reg_t0

/* First 8 integer arguments are passed in a0 - a7, exactly as
   the RISC-V calling convention requires. */
#define MAX_REG_ARGS   8

#define MAX_SYMS       4096
#define MAX_INSTRS     8192

/* `_start` is a fixed size stub generated twice: once to reserve
   the space (`main` offset is not known yet) and once more at the
   very end, when every function is laid out. */
#define START_INSTRS   11
#define START_SIZE     (START_INSTRS * 4)

/**********************************************
 * Per unit / per function state              *
 **********************************************/

/* key:   CRC-32 name of a function
   value: .text offset */
static hashmap_t mapping_fn;

struct jmp_fixup {
    /* .text offset of the `jal` to patch. */
    uint64_t seek;
    /* IR instruction index to land on. */
    uint64_t instr_idx;
};

struct call_fixup {
    uint64_t seek;
    uint64_t crc;
    char     name[128];
};

typedef vector_t(struct jmp_fixup)  jmp_fixup_vector_t;
typedef vector_t(struct call_fixup) call_fixup_vector_t;

static jmp_fixup_vector_t  jmp_fixups;
static call_fixup_vector_t call_fixups;

/* Stack offset (relative to `sp`) of each symbol. */
static int64_t sym_off  [MAX_SYMS];
/* Width in bytes used to load/store the symbol. */
static int     sym_bytes[MAX_SYMS];
/* .text offset of each IR instruction of the current function. */
static int64_t instr_off[MAX_INSTRS];

/* Size of the current stack frame, `sp` relative. */
static int frame_size;
/* Return type of the function being generated. */
static enum data_type fn_ret_type;

/**********************************************
 * Helpers                                    *
 **********************************************/

static int64_t offset_of(uint64_t idx)
{
    if (idx >= MAX_SYMS || sym_off[idx] < 0)
        weak_fatal_error("Cannot get stack offset for `t%lu`", idx);

    return sym_off[idx];
}

static int bytes_of(uint64_t idx)
{
    if (idx >= MAX_SYMS || sym_off[idx] < 0)
        weak_fatal_error("Cannot get size for `t%lu`", idx);

    return sym_bytes[idx];
}

static void load_scalar(int dst, int base, int off, int bytes)
{
    switch (bytes) {
    case 1:  back_end_native_lb(dst, base, off); break;
    case 2:  back_end_native_lh(dst, base, off); break;
    case 4:  back_end_native_lw(dst, base, off); break;
    default: back_end_native_ld(dst, base, off); break;
    }
}

static void store_scalar(int src, int base, int off, int bytes)
{
    switch (bytes) {
    case 1:  back_end_native_sb(src, base, off); break;
    case 2:  back_end_native_sh(src, base, off); break;
    case 4:  back_end_native_sw(src, base, off); break;
    default: back_end_native_sd(src, base, off); break;
    }
}

static int pool_reg(int depth)
{
    if (depth >= REG_POOL_SIZE)
        weak_fatal_error("Expression is too deep (%d), no free registers", depth);

    return reg_pool[depth];
}

static int fpool_reg(int depth)
{
    if (depth >= FREG_POOL_SIZE)
        weak_fatal_error("Expression is too deep (%d), no free registers", depth);

    return freg_pool[depth];
}

/**********************************************
 * Expression types                           *
 **********************************************/

static bool tok_is_comparison(enum token_type op)
{
    switch (op) {
    case TOK_EQ:
    case TOK_NEQ:
    case TOK_GT:
    case TOK_LT:
    case TOK_GE:
    case TOK_LE:
    case TOK_AND:
    case TOK_OR:
        return 1;
    default:
        return 0;
    }
}

static bool is_float_sym(struct ir_sym *sym)
{
    if (sym->addr_of)
        return 0;

    if (!sym->deref && sym->type_info.ptr_depth > 0)
        return 0;

    return sym->type_info.dt == D_T_FLOAT;
}

/* Comparisons always yield an integer, everything else keeps the
   type of its operands (the front end inserts no mixed-type
   arithmetic). */
static bool is_float_expr(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM:
        return ((struct ir_imm *) ir->ir)->type == IMM_FLOAT;
    case IR_SYM:
        return is_float_sym(ir->ir);
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        if (tok_is_comparison(bin->op))
            return 0;

        return is_float_expr(bin->lhs);
    }
    case IR_FN_CALL:
        return ((struct ir_fn_call *) ir->ir)->type_info.dt == D_T_FLOAT;
    default:
        return 0;
    }
}

/**********************************************
 * Stack frame                                *
 **********************************************/

static uint64_t alloca_bytes(struct ir_alloca *a)
{
    if (a->ptr_depth > 0)
        return 8;

    return ir_type_size(a->dt);
}

static uint64_t alloca_array_bytes(struct ir_alloca_array *a)
{
    uint64_t siz = 1;

    for (uint64_t i = 0; i < a->arity_size; ++i)
        siz *= a->arity[i];

    return siz * ir_type_size(a->dt);
}

static uint64_t align_up_8(uint64_t v)
{
    return (v + 7) & ~((uint64_t) 7);
}

static void reserve_slot(uint64_t idx, uint64_t bytes, uint64_t *off)
{
    if (idx >= MAX_SYMS)
        weak_fatal_error("Too many symbols (t%lu)", idx);

    sym_off[idx]   = (int64_t) *off;
    sym_bytes[idx] = (int) (bytes > 8 ? 8 : bytes);

    *off += align_up_8(bytes);
}

/* Walks over the function and gives every variable its own slot.
   Returns size of the variable area in bytes. */
static uint64_t assign_slots(struct ir_fn_decl *fn)
{
    uint64_t off = LOCALS_OFF;

    for (struct ir_node *it = fn->args; it; it = it->next) {
        if (it->type != IR_ALLOCA)
            weak_fatal_error("Only scalar function arguments are supported");

        struct ir_alloca *a = it->ir;
        reserve_slot(a->idx, alloca_bytes(a), &off);
    }

    for (struct ir_node *it = fn->body; it; it = it->next) {
        switch (it->type) {
        case IR_ALLOCA: {
            struct ir_alloca *a = it->ir;
            reserve_slot(a->idx, alloca_bytes(a), &off);
            break;
        }
        case IR_ALLOCA_ARRAY: {
            struct ir_alloca_array *a = it->ir;
            reserve_slot(a->idx, alloca_array_bytes(a), &off);
            /* Arrays are referred by address. */
            sym_bytes[a->idx] = 8;
            break;
        }
        default:
            break;
        }
    }

    return off - LOCALS_OFF;
}

static void spill_pool()
{
    for (int i = 0; i < REG_POOL_SIZE; ++i)
        back_end_native_sd(reg_pool[i], risc_v_reg_sp, i * 8);

    for (int i = 0; i < FREG_POOL_SIZE; ++i)
        back_end_native_fsw(freg_pool[i], risc_v_reg_sp, FSAVE_OFF + i * 8);
}

static void reload_pool()
{
    for (int i = 0; i < REG_POOL_SIZE; ++i)
        back_end_native_ld(reg_pool[i], risc_v_reg_sp, i * 8);

    for (int i = 0; i < FREG_POOL_SIZE; ++i)
        back_end_native_flw(freg_pool[i], risc_v_reg_sp, FSAVE_OFF + i * 8);
}

/**********************************************
 * Expressions                                *
 **********************************************/

static void emit_expr (struct ir_node *ir, int dst,  int depth);
static void emit_fexpr(struct ir_node *ir, int fdst, int depth);

static void emit_imm(struct ir_imm *imm, int dst)
{
    switch (imm->type) {
    case IMM_BOOL: back_end_native_li(dst, imm->imm.__bool); break;
    case IMM_CHAR: back_end_native_li(dst, imm->imm.__char); break;
    case IMM_INT:  back_end_native_li(dst, imm->imm.__int);  break;
    case IMM_FLOAT:
        weak_fatal_error("Floating point immediate in integer context");
    default:
        weak_fatal_error("Unknown immediate type (numeric: %d)", imm->type);
    }
}

static void emit_fimm(struct ir_imm *imm, int fdst)
{
    union {
        float    f;
        int32_t  bits;
    } u;

    switch (imm->type) {
    case IMM_FLOAT: u.f = imm->imm.__float; break;
    /* Integer literal used where a float is expected. */
    case IMM_BOOL:  u.f = (float) imm->imm.__bool; break;
    case IMM_CHAR:  u.f = (float) imm->imm.__char; break;
    case IMM_INT:   u.f = (float) imm->imm.__int;  break;
    default:
        weak_fatal_error("Unknown immediate type (numeric: %d)", imm->type);
    }

    back_end_native_li(SCRATCH_REG, u.bits);
    back_end_native_fmv_w_x(fdst, SCRATCH_REG);
}

static void emit_sym(struct ir_sym *sym, int dst)
{
    int64_t off = offset_of(sym->idx);

    if (sym->addr_of) {
        back_end_native_addi(dst, risc_v_reg_sp, (int) off);
        return;
    }

    if (sym->deref) {
        uint64_t bytes = sym->type_info.ptr_depth > 1
            ? 8
            : ir_type_size(sym->type_info.dt);

        /* Load the pointer itself, then the pointee. */
        back_end_native_ld(dst, risc_v_reg_sp, (int) off);
        load_scalar(dst, dst, 0, (int) bytes);
        return;
    }

    load_scalar(dst, risc_v_reg_sp, (int) off, bytes_of(sym->idx));
}

static void emit_fsym(struct ir_sym *sym, int fdst)
{
    int64_t off = offset_of(sym->idx);

    if (sym->deref) {
        back_end_native_ld(SCRATCH_REG, risc_v_reg_sp, (int) off);
        back_end_native_flw(fdst, SCRATCH_REG, 0);
        return;
    }

    back_end_native_flw(fdst, risc_v_reg_sp, (int) off);
}

static void emit_binop(enum token_type op, int dst, int l, int r)
{
    /* `r` holds a temporary of the expression being folded right
       now, so it is free to be clobbered. */
    switch (op) {
    case TOK_PLUS:    back_end_native_add (dst, l, r); break;
    case TOK_MINUS:   back_end_native_sub (dst, l, r); break;
    case TOK_STAR:    back_end_native_mul (dst, l, r); break;
    case TOK_SLASH:   back_end_native_div (dst, l, r); break;
    case TOK_MOD:     back_end_native_mod (dst, l, r); break;
    case TOK_BIT_AND: back_end_native_and (dst, l, r); break;
    case TOK_BIT_OR:  back_end_native_or  (dst, l, r); break;
    case TOK_XOR:     back_end_native_xor (dst, l, r); break;
    case TOK_SHL:     back_end_native_sll (dst, l, r); break;
    case TOK_SHR:     back_end_native_sra (dst, l, r); break;
    case TOK_LT:      back_end_native_slt (dst, l, r); break;
    case TOK_GT:      back_end_native_slt (dst, r, l); break;
    case TOK_EQ:
        back_end_native_sub  (dst, l, r);
        back_end_native_sltiu(dst, dst, 1);
        break;
    case TOK_NEQ:
        back_end_native_sub (dst, l, r);
        back_end_native_sltu(dst, risc_v_reg_zero, dst);
        break;
    case TOK_LE:
        back_end_native_slt (dst, r, l);
        back_end_native_xori(dst, dst, 1);
        break;
    case TOK_GE:
        back_end_native_slt (dst, l, r);
        back_end_native_xori(dst, dst, 1);
        break;
    case TOK_AND:
        back_end_native_sltu(dst, risc_v_reg_zero, l);
        back_end_native_sltu(r,   risc_v_reg_zero, r);
        back_end_native_and (dst, dst, r);
        break;
    case TOK_OR:
        back_end_native_or  (dst, l, r);
        back_end_native_sltu(dst, risc_v_reg_zero, dst);
        break;
    default:
        weak_fatal_error("Unsupported binary operation `%s`", tok_to_string(op));
    }
}

static void emit_fbinop(enum token_type op, int fdst, int l, int r)
{
    switch (op) {
    case TOK_PLUS:  back_end_native_fadd(fdst, l, r); break;
    case TOK_MINUS: back_end_native_fsub(fdst, l, r); break;
    case TOK_STAR:  back_end_native_fmul(fdst, l, r); break;
    case TOK_SLASH: back_end_native_fdiv(fdst, l, r); break;
    default:
        weak_fatal_error(
            "Unsupported floating point operation `%s`",
            tok_to_string(op)
        );
    }
}

/* Comparison of two floats, the result is an integer 0 or 1. */
static void emit_fcmp(enum token_type op, int dst, int l, int r)
{
    switch (op) {
    case TOK_LT: back_end_native_flt(dst, l, r); break;
    case TOK_GT: back_end_native_flt(dst, r, l); break;
    case TOK_LE: back_end_native_fle(dst, l, r); break;
    case TOK_GE: back_end_native_fle(dst, r, l); break;
    case TOK_EQ: back_end_native_feq(dst, l, r); break;
    case TOK_NEQ:
        back_end_native_feq (dst, l, r);
        back_end_native_xori(dst, dst, 1);
        break;
    case TOK_AND:
    case TOK_OR: {
        /* Compare both operands against 0.0 and fold as integers. */
        int zero = fpool_reg(FREG_POOL_SIZE - 1);

        back_end_native_fmv_w_x(zero, risc_v_reg_zero);
        back_end_native_feq (dst, l, zero);
        back_end_native_xori(dst, dst, 1);
        back_end_native_feq (SCRATCH_REG, r, zero);
        back_end_native_xori(SCRATCH_REG, SCRATCH_REG, 1);

        if (op == TOK_AND)
            back_end_native_and(dst, dst, SCRATCH_REG);
        else
            back_end_native_or (dst, dst, SCRATCH_REG);
        break;
    }
    default:
        weak_fatal_error(
            "Unsupported floating point comparison `%s`",
            tok_to_string(op)
        );
    }
}

static void emit_bin_float(struct ir_bin *bin, int dst, int depth)
{
    /* Only comparisons reach here: a float arithmetic node is
       dispatched to emit_fbin() by is_float_expr(). */
    int lhs = fpool_reg(depth);
    int rhs = fpool_reg(depth + 1);

    emit_fexpr(bin->lhs, lhs, depth);
    emit_fexpr(bin->rhs, rhs, depth + 1);
    emit_fcmp(bin->op, dst, lhs, rhs);
}

static void emit_bin_integral(struct ir_bin *bin, int dst, int depth)
{
    int lhs = pool_reg(depth);
    int rhs = pool_reg(depth + 1);

    emit_expr(bin->lhs, lhs, depth);
    emit_expr(bin->rhs, rhs, depth + 1);
    emit_binop(bin->op, dst, lhs, rhs);
}

static void emit_bin(struct ir_bin *bin, int dst, int depth)
{
    if (is_float_expr(bin->lhs) || is_float_expr(bin->rhs)) {
        emit_bin_float(bin, dst, depth);
    } else {
        emit_bin_integral(bin, dst, depth);
    }
}

static void emit_fbin(struct ir_bin *bin, int fdst, int depth)
{
    int lhs = fpool_reg(depth);
    int rhs = fpool_reg(depth + 1);

    emit_fexpr(bin->lhs, lhs, depth);
    emit_fexpr(bin->rhs, rhs, depth + 1);
    emit_fbinop(bin->op, fdst, lhs, rhs);
}

static void emit_call(struct ir_fn_call *call)
{
    int             argc  = 0;
    int             fargc = 0;
    struct ir_node *arg   = call->args;

    /* Arguments are plain symbols or immediates (guaranteed by the
       IR generator), so each of them lowers to a couple of
       instructions and cannot clobber the already prepared argument
       registers. */
    while (arg) {
        bool is_float = is_float_expr(arg);
        int  dst      = is_float
            ? risc_v_reg_fa0 + fargc
            : risc_v_reg_a0  + argc;

        if ((is_float ? fargc : argc) >= MAX_REG_ARGS)
            weak_fatal_error("Too many arguments to `%s`", call->name);

        switch (arg->type) {
        case IR_IMM:
            if (is_float) emit_fimm(arg->ir, dst); else emit_imm(arg->ir, dst);
            break;
        case IR_SYM:
            if (is_float) emit_fsym(arg->ir, dst); else emit_sym(arg->ir, dst);
            break;
        default:
            weak_fatal_error(
                "Cannot pass `%s` as function argument",
                ir_type_to_string(arg->type)
            );
        }

        if (is_float)
            ++fargc;
        else
            ++argc;

        arg = arg->next;
    }

    struct call_fixup f = {
        .seek = back_end_seek(),
        .crc  = crc32_string(call->name)
    };
    strncpy(f.name, call->name, sizeof (f.name) - 1);
    vector_push_back(call_fixups, f);

    /* Patched once every function offset is known. */
    back_end_native_call(0);
}

static void emit_expr(struct ir_node *ir, int dst, int depth)
{
    /* Float valued expression used where an integer is wanted. */
    if (ir->type != IR_BIN && is_float_expr(ir)) {
        int tmp = fpool_reg(depth);

        emit_fexpr(ir, tmp, depth);
        back_end_native_fcvt_w_s(dst, tmp);
        return;
    }

    switch (ir->type) {
    case IR_IMM: emit_imm(ir->ir, dst); break;
    case IR_SYM: emit_sym(ir->ir, dst); break;
    case IR_BIN: emit_bin(ir->ir, dst, depth); break;
    case IR_FN_CALL:
        emit_call(ir->ir);
        back_end_native_mv(dst, back_end_return_reg());
        break;
    default:
        weak_fatal_error(
            "Cannot evaluate `%s` as an expression",
            ir_type_to_string(ir->type)
        );
    }
}

static void emit_fexpr(struct ir_node *ir, int fdst, int depth)
{
    /* Integer valued expression used where a float is wanted. */
    if (!is_float_expr(ir) && ir->type != IR_IMM) {
        int tmp = pool_reg(depth);

        emit_expr(ir, tmp, depth);
        back_end_native_fcvt_s_w(fdst, tmp);
        return;
    }

    switch (ir->type) {
    case IR_IMM: emit_fimm(ir->ir, fdst); break;
    case IR_SYM: emit_fsym(ir->ir, fdst); break;
    case IR_BIN: emit_fbin(ir->ir, fdst, depth); break;
    case IR_FN_CALL:
        emit_call(ir->ir);
        back_end_native_fmv(fdst, back_end_float_return_reg());
        break;
    default:
        weak_fatal_error(
            "Cannot evaluate `%s` as an expression",
            ir_type_to_string(ir->type)
        );
    }
}

/**********************************************
 * Statements                                 *
 **********************************************/

static void emit_jmp_to(uint64_t instr_idx)
{
    struct jmp_fixup f = {
        .seek      = back_end_seek(),
        .instr_idx = instr_idx
    };

    vector_push_back(jmp_fixups, f);
    back_end_native_jmp(0);
}

static void emit_store(struct ir_store *store)
{
    if (store->idx->type != IR_SYM)
        weak_fatal_error(
            "Cannot store to `%s`",
            ir_type_to_string(store->idx->type)
        );

    struct ir_sym *to = store->idx->ir;

    if (to->type_info.dt == D_T_FLOAT && to->type_info.ptr_depth == 0) {
        int fsrc = fpool_reg(0);

        emit_fexpr(store->body, fsrc, 0);

        if (to->deref) {
            back_end_native_ld(SCRATCH_REG, risc_v_reg_sp, (int) offset_of(to->idx));
            back_end_native_fsw(fsrc, SCRATCH_REG, 0);
        } else {
            back_end_native_fsw(fsrc, risc_v_reg_sp, (int) offset_of(to->idx));
        }
        return;
    }

    int src = pool_reg(0);

    emit_expr(store->body, src, 0);

    if (to->deref) {
        uint64_t bytes = to->type_info.ptr_depth > 1
            ? 8
            : ir_type_size(to->type_info.dt);
        int addr = pool_reg(1);

        back_end_native_ld(addr, risc_v_reg_sp, (int) offset_of(to->idx));
        store_scalar(src, addr, 0, (int) bytes);
        return;
    }

    store_scalar(src, risc_v_reg_sp, (int) offset_of(to->idx), bytes_of(to->idx));
}

static void emit_epilogue()
{
    reload_pool();
    back_end_native_epilogue(frame_size);
    back_end_native_ret();
}

static void emit_ret(struct ir_ret *ret)
{
    if (ret->body) {
        if (fn_ret_type == D_T_FLOAT) {
            int src = fpool_reg(0);

            emit_fexpr(ret->body, src, 0);
            back_end_native_fmv(back_end_float_return_reg(), src);
        } else {
            int src = pool_reg(0);

            emit_expr(ret->body, src, 0);
            back_end_native_mv(back_end_return_reg(), src);
        }
    }

    emit_epilogue();
}

static void emit_cond(struct ir_cond *cond)
{
    int reg = pool_reg(0);

    emit_expr(cond->cond, reg, 0);

    /* Skip the jump when the condition is false. Going through an
       unconditional `jal` keeps us free of the +-4 KiB reach of
       B-type branches. */
    back_end_native_beq(reg, risc_v_reg_zero, 2 * back_end_instr_size());
    emit_jmp_to(cond->target->instr_idx);
}

static void emit_instr(struct ir_node *ir)
{
    switch (ir->type) {
    /* Stack space for those is reserved in the prologue. */
    case IR_ALLOCA:
    case IR_ALLOCA_ARRAY:
    case IR_TYPE_DECL:
    case IR_FN_DECL:
    case IR_PHI:
        break;
    case IR_STORE:   emit_store(ir->ir); break;
    case IR_RET:     emit_ret(ir->ir); break;
    case IR_COND:    emit_cond(ir->ir); break;
    case IR_JUMP:    emit_jmp_to(((struct ir_jump *) ir->ir)->target->instr_idx); break;
    case IR_FN_CALL: emit_call(ir->ir); break;
    case IR_BIN:     emit_expr(ir, pool_reg(0), 0); break;
    default:
        weak_fatal_error(
            "Unsupported IR statement `%s`",
            ir_type_to_string(ir->type)
        );
    }
}

/**********************************************
 * Functions                                  *
 **********************************************/

static void apply_jmp_fixups()
{
    uint64_t end = back_end_seek();

    vector_foreach(jmp_fixups, i) {
        struct jmp_fixup *f = &vector_at(jmp_fixups, i);

        if (f->instr_idx >= MAX_INSTRS || instr_off[f->instr_idx] < 0)
            weak_fatal_error("Jump to unknown instruction %lu", f->instr_idx);

        back_end_seek_set(f->seek);
        back_end_native_jmp((int) (instr_off[f->instr_idx] - (int64_t) f->seek));
    }

    back_end_seek_set(end);
    vector_clear(jmp_fixups);
}

static void emit_fn(struct ir_fn_decl *fn)
{
    uint64_t off    = back_end_seek();
    uint64_t locals = 0;
    int      argc   = 0;
    int      fargc  = 0;

    hashmap_put(&mapping_fn, crc32_string(fn->name), off);
    back_end_emit_sym(fn->name, off);

    memset(sym_off,   0xFF, sizeof (sym_off));
    memset(instr_off, 0xFF, sizeof (instr_off));

    fn_ret_type = fn->ret_type;
    locals      = assign_slots(fn);
    frame_size  = (int) (SAVE_BYTES + locals);

    back_end_native_prologue(frame_size);
    spill_pool();

    /* Move incoming arguments to their stack slots. */
    for (struct ir_node *it = fn->args; it; it = it->next) {
        struct ir_alloca *a = it->ir;

        if (a->dt == D_T_FLOAT && a->ptr_depth == 0) {
            back_end_native_fsw(
                risc_v_reg_fa0 + fargc,
                risc_v_reg_sp,
                (int) offset_of(a->idx)
            );
            ++fargc;
            continue;
        }

        store_scalar(
            risc_v_reg_a0 + argc,
            risc_v_reg_sp,
            (int) offset_of(a->idx),
            bytes_of(a->idx)
        );
        ++argc;
    }

    for (struct ir_node *it = fn->body; it; it = it->next) {
        if (it->instr_idx < MAX_INSTRS)
            instr_off[it->instr_idx] = (int64_t) back_end_seek();

        emit_instr(it);
    }

    /* Fallthrough return for void functions and for functions
       whose last statement is not `ret`. */
    emit_epilogue();

    apply_jmp_fixups();
}

/**********************************************
 * Entry stub                                 *
 **********************************************/

/* _start calls main(), writes the 32-bit result to stdout and
   exits. The result is written instead of being passed to exit(),
   since the exit status is truncated to 8 bits by the kernel. */
static void emit_start(uint64_t main_off)
{
    uint64_t at = back_end_seek();

    back_end_native_addi(risc_v_reg_sp, risc_v_reg_sp, -16);
    back_end_native_call((int) (main_off - (at + back_end_instr_size())));
    back_end_native_sw(back_end_return_reg(), risc_v_reg_sp, 0);

    back_end_native_li(risc_v_reg_a0, 1); /* stdout */
    back_end_native_addi(risc_v_reg_a1, risc_v_reg_sp, 0);
    back_end_native_li(risc_v_reg_a2, 4);
    back_end_native_li(risc_v_reg_a7, __NR_write);
    back_end_native_ecall();

    back_end_native_li(risc_v_reg_a0, 0);
    back_end_native_li(risc_v_reg_a7, __NR_exit);
    back_end_native_ecall();

    if (back_end_seek() - at != START_SIZE)
        weak_fatal_error(
            "_start stub size mismatch: %lu != %d",
            back_end_seek() - at, START_SIZE
        );
}

static void apply_call_fixups()
{
    uint64_t end = back_end_seek();

    vector_foreach(call_fixups, i) {
        struct call_fixup *f  = &vector_at(call_fixups, i);
        bool               ok = 0;
        uint64_t           to = hashmap_get(&mapping_fn, f->crc, &ok);

        if (!ok)
            weak_fatal_error("Cannot find `%s` function", f->name);

        back_end_seek_set(f->seek);
        back_end_native_call((int) ((int64_t) to - (int64_t) f->seek));
    }

    back_end_seek_set(end);
    vector_clear(call_fixups);
}

void back_end_gen(struct ir_unit *unit)
{
    bool     ok       = 0;
    uint64_t main_off = 0;
    uint64_t end      = 0;

    hashmap_reset(&mapping_fn, 32);
    vector_clear(jmp_fixups);
    vector_clear(call_fixups);

    back_end_seek_set(0);
    back_end_emit_sym("_start", 0);

    /* Reserve the stub, `main` is not laid out yet. */
    emit_start(0);

    for (struct ir_node *it = unit->fn_decls; it; it = it->next)
        emit_fn(it->ir);

    apply_call_fixups();

    main_off = hashmap_get(&mapping_fn, crc32_string("main"), &ok);
    if (!ok)
        weak_fatal_error("No `main` function");

    end = back_end_seek();
    back_end_seek_set(0);
    emit_start(main_off);
    back_end_seek_set(end);
}
