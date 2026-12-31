/* emit.c - Code generator.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "back_end/emit.h"
#include "back_end/back_end.h"
#include "back_end/native.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_dump.h"
#include "middle_end/ir/regalloc.h"
#include "util/alloc.h"
#include "util/crc32.h"
#include "util/hashmap.h"
#include "util/unreachable.h"
#include "util/vector.h"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/**********************************************
 ** Per unit / per function state            **
 **********************************************/

/* key:   CRC-32 name of a function
   value: .text offset */
static hashmap_t back_end_mapping_fn;

enum back_end_jmp_kind {
    JMP_KIND_JMP,
    JMP_KIND_BR_SHORT,
    JMP_KIND_BR_FAR
};

struct back_end_jmp_fixup {
    uint64_t seek;
    uint64_t instr_idx;
    int      kind;
    int      reg;
    int      br_idx;
    bool     zero;
};

struct back_end_call_fixup {
    uint64_t seek;
    uint64_t crc;
    char     name[128];
};

static bool back_end_relocatable;
static vector_t(struct back_end_reloc) back_end_relocations;

/* Loads of address of objects with static storage, whose
   displacement is resolved after all code is laid out. */
static vector_t(struct back_end_data_ref) back_end_addr_fixups;
static struct ir_unit                      *back_end_unit;

const struct back_end_data_ref *back_end_data_refs(uint64_t *count)
{
    *count = back_end_addr_fixups.count;
    return back_end_addr_fixups.data;
}

const struct ir_unit *back_end_last_unit()
{
    return back_end_unit;
}

typedef vector_t(struct back_end_jmp_fixup)  jmp_fixup_vector_t;
typedef vector_t(struct back_end_call_fixup) call_fixup_vector_t;
/* .text offsets of the jumps to the epilogue of the current
   function. */
typedef vector_t(uint64_t) epi_fixup_vector_t;

/* Which IR statement every .text range came from. An entry
   covers the bytes up to the offset of the next one. */
static vector_t(struct back_end_map_entry) back_end_map_entries;
static const char                         *back_end_fn_name;

static void back_end_map_add(enum back_end_map_kind kind, uint64_t instr_idx, uint64_t off)
{
    struct back_end_map_entry entry = {
        .kind      = kind,
        .fn        = back_end_fn_name,
        .instr_idx = instr_idx,
        .off       = off
    };
    vector_push_back(back_end_map_entries, entry);
}

const struct back_end_map_entry *back_end_map(uint64_t *count)
{
    *count = back_end_map_entries.count;
    return *count ? &vector_at(back_end_map_entries, 0) : NULL;
}

static jmp_fixup_vector_t  back_end_jmp_fixups;
static call_fixup_vector_t back_end_call_fixups;
static epi_fixup_vector_t  back_end_epi_fixups;

/* Offset of the slot preserving each pool register, -1 when the
   register is not touched by the function. */
static int     back_end_save_off [back_end_reg_pool_size];
static int     back_end_fsave_off[back_end_freg_pool_size];
static int     back_end_save_area;
/* Tables indexed by variables and instructions of function are
   sized for each function, see back_end_reserve_tables(). */
#define back_end_min_table  65536
static uint64_t back_end_max_symbols;
static uint64_t back_end_max_instrs;
static int64_t *back_end_sym_off; /* Stack offset relative to sp. */
static int     *back_end_sym_bytes; /* Size of stored symbols. */
static bool    *back_end_sym_unsigned; /* Value is zero-extended. */
static int     *back_end_sym_elem; /* Element size of array symbols. */
static int64_t *back_end_sym_array_bytes; /* Total size of array symbols. */
/* Variables whose slot the generated code accesses, collected by
   the discovery pass. Later passes give only these a slot. */
static bool    *back_end_slot_used;
static bool    back_end_trim_slots;
static int64_t *back_end_instr_off;  /* .text offset of each instruction. */
static int                        back_end_frame_size;   /* sp-relative size of the current frame. */
static enum data_type             back_end_fn_ret_type;
static uint64_t                   back_end_fn_ret_ptr_depth;
/* Variadic function: argument registers are saved at
   back_end_va_regs_off, named arguments passed on stack
   take back_end_va_named_stack bytes. */
static bool                       back_end_fn_variadic;
static int                        back_end_va_regs_off;
static int                        back_end_va_named_stack;
static const struct ir_reg_alloc *back_end_fn_regs;
static struct ir_node            *back_end_fn_last_stmt; /* Last statement being generated. */
static struct ir_node            *back_end_fn_body;
static int64_t                    back_end_fn_epilogue;  /* .text offset of the epilogue. */
static bool                       back_end_fn_has_call;
static int                        back_end_br_count;
static bool                       *back_end_live;
static bool                       *back_end_target;
static bool                       *back_end_short_br;

/**********************************************
 ** Register budget                          **
 **********************************************/

/* Registers of each pool reserved for intermediate results of
   expressions. The IR allows no nested binary operations, so two
   registers per pool are enough to fold any of them; the last
   floating point one additionally holds 0.0 when a float is used
   as a truth value.

   Everything beyond the reserve belongs to the register
   allocator: `back_end_var_regs` registers hold variables and
   the IR_REG_SCRATCH ones after them carry reloads of spilled
   variables. */
#define back_end_tmp_regs   2
#define back_end_ftmp_regs  3
#define back_end_var_regs  (back_end_reg_pool_size  - back_end_tmp_regs  - IR_REG_SCRATCH)
#define back_end_fvar_regs (back_end_freg_pool_size - back_end_ftmp_regs - IR_REG_SCRATCH)

/* Pool registers the function being generated touches. Exactly
   these have to be preserved, and only these need a slot in the
   frame: registers of a callee saved pool are stored there by
   the prologue, the ones of a caller saved pool around each
   call. The set is collected by a first pass over the function
   (see back_end_put_fn()). */
static uint32_t back_end_used_regs_mask;
static uint32_t back_end_used_fregs_mask;

/* Sets of virtual registers: integer ones in the low half,
   floating point ones in the high half. back_end_live_all stands
   for every pool register, expression temporaries included. */
#define back_end_live_all UINT64_MAX

struct back_end_flow_node {
    struct ir_node *node;
    uint64_t        live_in;
};

static vector_t(struct back_end_flow_node) back_end_flow;
/* Position in `back_end_flow`, where a jump to each instruction
   lands, or -1. */
static int64_t *back_end_flow_pos;
/* Registers to preserve around the call of each statement, their
   union over the function, and the set of the current statement. */
static uint64_t *back_end_call_live;
static uint64_t back_end_call_live_any;
static uint64_t back_end_fn_call_live;

static void back_end_reg_touch(uint64_t pool_idx)
{
    back_end_used_regs_mask |= 1u << pool_idx;
}

static void back_end_freg_touch(uint64_t pool_idx)
{
    back_end_used_fregs_mask |= 1u << pool_idx;
}

static bool back_end_reg_used(uint64_t pool_idx)
{
    return back_end_used_regs_mask & (1U << pool_idx);
}

static bool back_end_freg_used(uint64_t pool_idx)
{
    return back_end_used_fregs_mask & (1U << pool_idx);
}

/* Virtual register number, as given by the allocator, to a
   hardware one. */
static int back_end_hw_reg(int virtual_reg)
{
    uint64_t idx = (uint64_t) (back_end_tmp_regs + virtual_reg);

    if (virtual_reg < 0 || idx >= back_end_reg_pool_size) {
        weak_fatal_error("Bad virtual register #reg%d", virtual_reg);
    }
    back_end_reg_touch(idx);
    return back_end_reg_pool[idx];
}

static int back_end_hw_freg(int virtual_reg)
{
    uint64_t idx = (uint64_t) (back_end_ftmp_regs + virtual_reg);

    if (virtual_reg < 0 || idx >= back_end_freg_pool_size) {
        weak_fatal_error("Bad virtual floating point register #reg%d", virtual_reg);
    }
    back_end_freg_touch(idx);
    return back_end_freg_pool[idx];
}

/* Variables of floating point class are the ones the allocator
   keeps in the floating point pool. A pointer to float is an
   integer as far as registers are concerned. */
static bool back_end_var_in_float_reg(uint64_t idx)
{
    if (!back_end_fn_regs || idx >= back_end_fn_regs->vars_count) {
        return 0;
    }
    return back_end_fn_regs->vars[idx].class == IR_REG_CLASS_FLOAT;
}

/* Hardware register currently holding the value of a symbol, or
   -1 when the symbol has to be loaded from its stack slot.

   For a dereferenced symbol the register holds the pointer, not
   the pointee. */
static int back_end_sym_hw_reg(struct ir_node *node)
{
    struct ir_sym *sym = NULL;

    if (node->type != IR_SYM || node->claimed_reg == IR_NO_CLAIMED_REG) {
        return -1;
    }
    sym = node->ir;

    /* Taking an address requires a stack slot. */
    if (sym->addr_of) {
        return -1;
    }
    return back_end_var_in_float_reg(sym->idx)
         ? back_end_hw_freg(node->claimed_reg)
         : back_end_hw_reg(node->claimed_reg);
}

/* Register usable as an operand of a native instruction without
   any preparation. */
static int back_end_operand_reg(struct ir_node *node, bool want_float)
{
    struct ir_sym *sym = NULL;

    if (node->type != IR_SYM) {
        return -1;
    }
    sym = node->ir;

    if (sym->deref || sym->addr_of) {
        return -1;
    }
    if (back_end_var_in_float_reg(sym->idx) != want_float) {
        return -1;
    }
    return back_end_sym_hw_reg(node);
}

/**********************************************
 ** Helpers                                  **
 **********************************************/

static int64_t back_end_offset_of(uint64_t idx)
{
    if (idx >= back_end_max_symbols || back_end_sym_off[idx] < 0) {
        weak_fatal_error("Cannot get stack offset for `t%lu`", idx);
    }
    back_end_slot_used[idx] = 1;
    return back_end_sym_off[idx];
}

static int back_end_bytes_of(uint64_t idx)
{
    if (idx >= back_end_max_symbols || back_end_sym_bytes[idx] <= 0) {
        weak_fatal_error("Cannot get size for `t%lu`", idx);
    }
    return back_end_sym_bytes[idx];
}

static int back_end_array_elem_of(struct ir_node *node)
{
    struct ir_sym *sym = NULL;

    if (node->type != IR_SYM) {
        return 0;
    }
    sym = node->ir;

    if (sym->deref || sym->idx >= back_end_max_symbols) {
        return 0;
    }
    return back_end_sym_elem[sym->idx];
}

/* Base address of an array, which is the slot it occupies. */
static void back_end_put_array_base(struct ir_node *node, int dst)
{
    struct ir_sym *sym = node->ir;

    back_end_native_addi(dst, back_end_reg_sp, (int) back_end_offset_of(sym->idx));
}

/* Loaded value is extended to register size according to its
   signedness, see back_end_put_extend(). */
static void back_end_load_scalar(int dst, int base, int off, int bytes, bool is_unsigned)
{
    switch (bytes) {
    case 1:  is_unsigned ? back_end_native_lbu(dst, base, off) : back_end_native_lb(dst, base, off); break;
    case 2:  is_unsigned ? back_end_native_lhu(dst, base, off) : back_end_native_lh(dst, base, off); break;
    case 4:  is_unsigned ? back_end_native_lwu(dst, base, off) : back_end_native_lw(dst, base, off); break;
    default: back_end_native_ld(dst, base, off); break;
    }
}

/* Register holds integer extended to its full size: signed
   value is sign-extended, unsigned one is zero-extended. */
static void back_end_put_extend(int reg, enum data_type dt)
{
    switch (dt) {
    case D_T_INT:    back_end_native_sext_w(reg, reg); break;
    case D_T_UINT:   back_end_native_zext_w(reg, reg); break;
    case D_T_SHORT:  back_end_native_sext_h(reg, reg); break;
    case D_T_USHORT: back_end_native_zext_h(reg, reg); break;
    case D_T_CHAR:   back_end_native_sext_b(reg, reg); break;
    case D_T_UCHAR:
    case D_T_BOOL: /* Fall through. */
        back_end_native_zext_b(reg, reg);
        break;
    default:
        break;
    }
}

/* Pointee of dereferenced symbol is unsigned integer. */
static bool back_end_deref_unsigned(struct ir_sym *sym)
{
    return sym->type_info.ptr_depth <= 1 && data_type_is_unsigned(sym->type_info.dt);
}

static bool back_end_is_unsigned_expr(struct ir_node *ir)
{
    if (ir->type != IR_SYM) {
        return 0;
    }

    struct ir_sym *sym = ir->ir;

    if (sym->addr_of) {
        return 0;
    }
    if (sym->deref) {
        return back_end_deref_unsigned(sym);
    }
    return sym->type_info.ptr_depth == 0 && data_type_is_unsigned(sym->type_info.dt);
}

static void back_end_store_scalar(int src, int base, int off, int bytes)
{
    switch (bytes) {
    case 1:  back_end_native_sb(src, base, off); break;
    case 2:  back_end_native_sh(src, base, off); break;
    case 4:  back_end_native_sw(src, base, off); break;
    default: back_end_native_sd(src, base, off); break;
    }
}

static void back_end_mv(int dst, int src)
{
    if (dst != src) {
        back_end_native_mv(dst, src);
    }
}

static void back_end_fmv(int dst, int src)
{
    if (dst != src) {
        back_end_native_fmv(dst, src);
    }
}

static int back_end_pool_reg(uint64_t depth)
{
    if (depth >= back_end_tmp_regs) {
        weak_fatal_error("Expression is too deep (%lu), no free registers", depth);
    }
    back_end_reg_touch(depth);

    return back_end_reg_pool[depth];
}

static int back_end_fpool_reg(uint64_t depth)
{
    if (depth + 1 >= back_end_ftmp_regs) {
        weak_fatal_error("Expression is too deep (%lu), no free registers", depth);
    }
    back_end_freg_touch(depth);

    return back_end_freg_pool[depth];
}

/* Holds 0.0 while a floating point value is folded as a truth
   value. Not part of the expression reserve. */
static int back_end_fpool_zero_reg()
{
    back_end_freg_touch(back_end_ftmp_regs - 1);
    return back_end_freg_pool[back_end_ftmp_regs - 1];
}

/**********************************************
 ** Expression types                         **
 **********************************************/

static bool back_end_tok_is_cmp(enum token_type op)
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

static bool back_end_is_float_sym(struct ir_sym *sym)
{
    if (sym->addr_of) {
        return 0;
    }
    /* Array is the address of its first element. */
    if (!sym->deref && sym->idx < back_end_max_symbols && back_end_sym_elem[sym->idx] > 0) {
        return 0;
    }
    /* Pointer, or pointer loaded through another one: `*p`
       with `float **p`. */
    if (sym->type_info.ptr_depth > (sym->deref ? 1 : 0)) {
        return 0;
    }

    return data_type_is_float(sym->type_info.dt);
}

/* Floating point value, which memory keeps in single precision.
   Registers always hold binary64, so `float` is converted when
   loaded, stored and passed to or returned from functions. */
static bool back_end_is_single_sym(struct ir_sym *sym)
{
    return back_end_is_float_sym(sym) && sym->type_info.dt == D_T_FLOAT;
}

static bool back_end_is_single_expr(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM:
        return ((struct ir_imm *) ir->ir)->single;
    case IR_SYM:
        return back_end_is_single_sym(ir->ir);
    case IR_FN_CALL: {
        struct ir_fn_call *c = ir->ir;
        return c->type_info.dt == D_T_FLOAT && c->type_info.ptr_depth == 0;
    }
    default:
        return 0;
    }
}

/* Single precision temporary for conversions, not part of the
   expression reserve. */
static int back_end_fpool_zero_reg();

/* Value of floating point register `src` rounded to single
   precision is stored. */
static void back_end_put_fstore_single(int src, int base, int off)
{
    int tmp = back_end_fpool_zero_reg();
    back_end_native_fcvt_s_d(tmp, src);
    back_end_native_fsw(tmp, base, off);
}

static void back_end_put_fstore(int src, int base, int off, bool single)
{
    if (single) {
        back_end_put_fstore_single(src, base, off);
    } else {
        back_end_native_fsd(src, base, off);
    }
}

static void back_end_put_fload(int fdst, int base, int off, bool single)
{
    if (single) {
        back_end_native_flw(fdst, base, off);
        back_end_native_fcvt_d_s(fdst, fdst);
    } else {
        back_end_native_fld(fdst, base, off);
    }
}

/* Comparisons always yield an integer, everything else keeps the
   type of its operands (the front end inserts no mixed-type
   arithmetic). */
static bool back_end_is_float_expr(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM:
        return ((struct ir_imm *) ir->ir)->type == IMM_FLOAT;
    case IR_SYM:
        return back_end_is_float_sym(ir->ir);
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        if (back_end_tok_is_cmp(bin->op)) {
            return 0;
        }
        return back_end_is_float_expr(bin->lhs);
    }
    case IR_FN_CALL: {
        struct ir_fn_call *c = ir->ir;
        return data_type_is_float(c->type_info.dt) && c->type_info.ptr_depth == 0;
    }
    default:
        return 0;
    }
}

/* The expression can only evaluate to 0 or 1, so it needs
   neither narrowing nor a comparison against zero. */
static bool back_end_yields_boolean(struct ir_node *ir)
{
    if (ir->type != IR_BIN) {
        return 0;
    }
    return back_end_tok_is_cmp(((struct ir_bin *) ir->ir)->op);
}

/**********************************************
 ** Stack frame                              **
 **********************************************/

static uint64_t back_end_alloca_bytes(struct ir_alloca *a)
{
    if (a->ptr_depth > 0) {
        return 8;
    }
    return ir_type_size(a->dt);
}

static uint64_t back_end_alloca_array_bytes(struct ir_alloca_array *a)
{
    uint64_t siz = 1;

    for (uint64_t i = 0; i < a->arity_size; ++i) {
        siz *= a->arity[i];
    }
    return siz * ir_type_size(a->dt);
}

static uint64_t back_end_align_up_8(uint64_t v)
{
    return (v + 7) & ~((uint64_t) 7);
}

/* Variable the allocator keeps in a register for the whole
   function: nothing ever addresses its stack slot. */
static bool back_end_var_in_reg(uint64_t idx)
{
    const struct ir_reg_var *v = NULL;

    if (!back_end_fn_regs || idx >= back_end_fn_regs->vars_count) {
        return 0;
    }
    v = &back_end_fn_regs->vars[idx];

    return v->used && !v->memory_only && !v->spilled && v->reg >= 0;
}

static void back_end_reserve_slot(uint64_t idx, uint64_t bytes, uint64_t *off)
{
    if (idx >= back_end_max_symbols) {
        weak_fatal_error("Too many symbols (t%lu)", idx);
    }
    back_end_sym_bytes[idx] = (int) (bytes > 8 ? 8 : bytes);

    /* Its home register is the only place it lives. */
    if (back_end_var_in_reg(idx)) {
        return;
    }
    if (back_end_trim_slots && !back_end_slot_used[idx]) {
        return;
    }
    /* Scalars align to their size, anything else to 8. */
    uint64_t align = bytes == 1 || bytes == 2 || bytes == 4 ? bytes : 8;

    *off = (*off + align - 1) & ~(align - 1);
    back_end_sym_off[idx] = (int64_t) *off;
    *off += bytes;
}

/* Pool registers of one class present in a set of virtual ones. */
static uint32_t back_end_pool_mask(uint64_t live, bool is_float)
{
    if (live == back_end_live_all) {
        return UINT32_MAX;
    }
    return is_float
        ? (uint32_t) (live >> 32) << back_end_ftmp_regs
        : (uint32_t)  live        << back_end_tmp_regs;
}

static int back_end_assign_saves()
{
    int off = 0;

    memset(back_end_save_off,  0xFF, sizeof (back_end_save_off));
    memset(back_end_fsave_off, 0xFF, sizeof (back_end_fsave_off));

    for (uint64_t i = 0; i < back_end_reg_pool_size; ++i) {
        if (!back_end_reg_used(i) || (!back_end_reg_pool_callee_saved &&
            !(back_end_pool_mask(back_end_call_live_any, 0) >> i & 1))) {
            continue;
        }
        back_end_save_off[i] = off;
        off += back_end_reg_save_bytes;
    }

    for (uint64_t i = 0; i < back_end_freg_pool_size; ++i) {
        if (!back_end_freg_used(i) || (!back_end_freg_pool_callee_saved &&
            !(back_end_pool_mask(back_end_call_live_any, 1) >> i & 1))) {
            continue;
        }
        back_end_fsave_off[i] = off;
        off += back_end_freg_save_bytes;
    }

    /* Variables that follow want an 8 byte boundary. */
    return (int) back_end_align_up_8((uint64_t) off);
}

/* Walks over the function and gives every variable its own slot.
   Returns size of the variable area in bytes. */
static uint64_t back_end_assign_slots(struct ir_fn_decl *fn)
{
    uint64_t off = (uint64_t) back_end_save_area;

    for (struct ir_node *it = fn->args; it; it = it->next) {
        if (it->type != IR_ALLOCA) {
            weak_fatal_error("Only scalar function arguments are supported");
        }
        struct ir_alloca *a = it->ir;
        back_end_reserve_slot(a->idx, back_end_alloca_bytes(a), &off);
        back_end_sym_unsigned[a->idx] = a->ptr_depth == 0 && data_type_is_unsigned(a->dt);
    }

    for (struct ir_node *it = fn->body; it; it = it->next) {
        switch (it->type) {
        case IR_ALLOCA: {
            struct ir_alloca *a = it->ir;
            back_end_reserve_slot(a->idx, back_end_alloca_bytes(a), &off);
            back_end_sym_unsigned[a->idx] = a->ptr_depth == 0 && data_type_is_unsigned(a->dt);
            break;
        }
        case IR_ALLOCA_ARRAY: {
            struct ir_alloca_array *a = it->ir;
            back_end_reserve_slot(a->idx, back_end_alloca_array_bytes(a), &off);
            back_end_sym_bytes[a->idx] = 8;
            back_end_sym_elem [a->idx] = (int) ir_type_size(a->dt);
            back_end_sym_array_bytes[a->idx] = (int64_t) back_end_alloca_array_bytes(a);
            break;
        }
        default:
            break;
        }
    }

    return back_end_align_up_8(off) - (uint64_t) back_end_save_area;
}

/* Who is responsible for the registers of a pool depends on the
   calling convention of the target. `callee_saved` selects the
   pools to deal with: 1 in the prologue and the epilogue, which
   preserve registers for the caller, 0 around a call, which
   would otherwise destroy the registers of the function itself.
   `live` narrows the set to what has to survive. */
static void back_end_spill_pool(bool callee_saved, uint64_t live)
{
    uint32_t regs  = back_end_pool_mask(live, 0);
    uint32_t fregs = back_end_pool_mask(live, 1);

    if (back_end_reg_pool_callee_saved == callee_saved) {
        for (uint64_t i = 0; i < back_end_reg_pool_size; ++i) {
            if (back_end_save_off[i] >= 0 && (regs >> i & 1)) {
                back_end_native_sd(back_end_reg_pool[i], back_end_reg_sp, back_end_save_off[i]);
            }
        }
    }
    if (back_end_freg_pool_callee_saved == callee_saved) {
        for (uint64_t i = 0; i < back_end_freg_pool_size; ++i) {
            if (back_end_fsave_off[i] >= 0 && (fregs >> i & 1)) {
                back_end_native_fsd(back_end_freg_pool[i], back_end_reg_sp, back_end_fsave_off[i]);
            }
        }
    }
}

static void back_end_reload_pool(bool callee_saved, uint64_t live)
{
    uint32_t regs  = back_end_pool_mask(live, 0);
    uint32_t fregs = back_end_pool_mask(live, 1);

    if (back_end_reg_pool_callee_saved == callee_saved) {
        for (uint64_t i = 0; i < back_end_reg_pool_size; ++i) {
            if (back_end_save_off[i] >= 0 && (regs >> i & 1)) {
                back_end_native_ld(back_end_reg_pool[i], back_end_reg_sp, back_end_save_off[i]);
            }
        }
    }
    if (back_end_freg_pool_callee_saved == callee_saved) {
        for (uint64_t i = 0; i < back_end_freg_pool_size; ++i) {
            if (back_end_fsave_off[i] >= 0 && (fregs >> i & 1)) {
                back_end_native_fld(back_end_freg_pool[i], back_end_reg_sp, back_end_fsave_off[i]);
            }
        }
    }
}

/**********************************************
 ** Expressions                              **
 **********************************************/

static void back_end_put_expr (struct ir_node *ir, int dst,  int depth);
static void back_end_put_fexpr(struct ir_node *ir, int fdst, int depth);

static void back_end_put_imm(struct ir_imm *imm, int dst)
{
    switch (imm->type) {
    case IMM_BOOL: back_end_native_li(dst, imm->imm.__bool); break;
    case IMM_CHAR: back_end_native_li(dst, imm->imm.__char); break;
    case IMM_INT:  back_end_native_li(dst, imm->imm.__int);  break;
    case IMM_LONG: back_end_native_li64(dst, imm->imm.__long); break;
    case IMM_FLOAT:
        weak_fatal_error("Floating point immediate in integer context");
    default:
        weak_fatal_error("Unknown immediate type (numeric: %d)", imm->type);
    }
}

static double back_end_fimm_value(struct ir_imm *imm)
{
    switch (imm->type) {
    case IMM_FLOAT: return imm->imm.__float;
    /* Integer literal used where a float is expected. */
    case IMM_BOOL:  return (double) imm->imm.__bool;
    case IMM_CHAR:  return (double) imm->imm.__char;
    case IMM_INT:   return (double) imm->imm.__int;
    case IMM_LONG:  return (double) imm->imm.__long;
    default:
        weak_fatal_error("Unknown immediate type (numeric: %d)", imm->type);
    }
}

/* Bits of binary64 value of immediate. */
static int64_t back_end_fimm_bits(struct ir_imm *imm)
{
    union {
        double   d;
        int64_t  bits;
    } u = { .d = back_end_fimm_value(imm) };

    return u.bits;
}

/* Bits of binary32 value of immediate. */
static int32_t back_end_fimm_single_bits(struct ir_imm *imm)
{
    union {
        float    f;
        int32_t  bits;
    } u = { .f = (float) back_end_fimm_value(imm) };

    return u.bits;
}

static void back_end_put_fimm(struct ir_imm *imm, int fdst)
{
    int64_t bits = back_end_fimm_bits(imm);

    /* +0.0 only, -0.0 has the sign bit set. */
    if (bits == 0) {
        back_end_native_fzero(fdst);
    } else {
        back_end_native_fli(fdst, bits);
    }
}

static void back_end_put_sym(struct ir_node *node, int dst)
{
    struct ir_sym *sym = node->ir;
    int            reg = -1;
    int64_t        off = 0;

    /* The array itself is its base address. */
    if (back_end_array_elem_of(node)) {
        back_end_put_array_base(node, dst);
        return;
    }

    reg = back_end_sym_hw_reg(node);

    if (reg >= 0) {
        if (sym->deref) {
            uint64_t bytes = sym->type_info.ptr_depth > 1
                ? 8
                : ir_type_size(sym->type_info.dt);

            back_end_load_scalar(dst, reg, 0, (int) bytes, back_end_deref_unsigned(sym));
        } else {
            back_end_mv(dst, reg);
        }
        return;
    }

    off = back_end_offset_of(sym->idx);

    if (sym->addr_of) {
        back_end_native_addi(dst, back_end_reg_sp, (int) off);
        return;
    }

    if (sym->deref) {
        uint64_t bytes = sym->type_info.ptr_depth > 1
            ? 8
            : ir_type_size(sym->type_info.dt);

        /* Load the pointer itself, then the pointee. */
        back_end_native_ld(dst, back_end_reg_sp, (int) off);
        back_end_load_scalar(dst, dst, 0, (int) bytes, back_end_deref_unsigned(sym));
        return;
    }

    back_end_load_scalar(dst, back_end_reg_sp, (int) off, back_end_bytes_of(sym->idx),
                         back_end_sym_unsigned[sym->idx]);
}

static void back_end_put_fsym(struct ir_node *node, int fdst)
{
    struct ir_sym *sym = node->ir;
    int            reg = back_end_sym_hw_reg(node);
    int64_t        off = 0;

    bool           single = back_end_is_single_sym(sym);

    if (reg >= 0) {
        /* A dereferenced symbol keeps the address in an integer register. */
        if (sym->deref) {
            back_end_put_fload(fdst, reg, 0, single);
        } else {
            back_end_fmv(fdst, reg);
        }
        return;
    }

    off = back_end_offset_of(sym->idx);

    if (sym->deref) {
        back_end_native_ld(back_end_reg_scratch, back_end_reg_sp, (int) off);
        back_end_put_fload(fdst, back_end_reg_scratch, 0, single);
        return;
    }

    back_end_put_fload(fdst, back_end_reg_sp, (int) off, single);
}

/* `dst` may be the same register as `l` or `r` (the home
   register of a variable being assigned to), so no operand is
   read after `dst` has been written. */
static void back_end_put_bin_op(enum token_type op, int dst, int l, int r, bool is_unsigned)
{
    if (is_unsigned) {
        switch (op) {
        case TOK_SLASH: back_end_native_divu(dst, l, r); return;
        case TOK_MOD:   back_end_native_modu(dst, l, r); return;
        case TOK_SHR:   back_end_native_srl (dst, l, r); return;
        case TOK_LT:    back_end_native_sltu(dst, l, r); return;
        case TOK_GT:    back_end_native_sgtu(dst, l, r); return;
        case TOK_LE:    back_end_native_sleu(dst, l, r); return;
        case TOK_GE:    back_end_native_sgeu(dst, l, r); return;
        default:        break;
        }
    }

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
    case TOK_GT:      back_end_native_sgt (dst, l, r); break;
    case TOK_LE:      back_end_native_sle (dst, l, r); break;
    case TOK_GE:      back_end_native_sge (dst, l, r); break;
    case TOK_EQ:      back_end_native_seq (dst, l, r); break;
    case TOK_NEQ:     back_end_native_sne (dst, l, r); break;
    case TOK_AND:
        back_end_native_snez(back_end_reg_scratch, r);
        back_end_native_snez(dst, l);
        back_end_native_and (dst, dst, back_end_reg_scratch);
        break;
    case TOK_OR:
        back_end_native_or  (dst, l, r);
        back_end_native_snez(dst, dst);
        break;
    default:
        weak_fatal_error("Unsupported binary operation `%s`", tok_to_string(op));
    }
}

static void back_end_put_f_bin_op(enum token_type op, int fdst, int l, int r)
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

static void back_end_put_f_cmp(enum token_type op, int dst, int l, int r)
{
    switch (op) {
    case TOK_LT:  back_end_native_flt(dst, l, r); break;
    case TOK_GT:  back_end_native_fgt(dst, l, r); break;
    case TOK_LE:  back_end_native_fle(dst, l, r); break;
    case TOK_GE:  back_end_native_fge(dst, l, r); break;
    case TOK_EQ:  back_end_native_feq(dst, l, r); break;
    case TOK_NEQ: back_end_native_fne(dst, l, r); break;
    case TOK_AND:
    case TOK_OR: {
        int zero = back_end_fpool_zero_reg();
        back_end_native_fzero(zero);
        back_end_native_fne(dst, l, zero);
        back_end_native_fne(back_end_reg_scratch, r, zero);
        if (op == TOK_AND) {
            back_end_native_and(dst, dst, back_end_reg_scratch);
        } else {
            back_end_native_or (dst, dst, back_end_reg_scratch);
        }
        break;
    }
    default:
        weak_fatal_error(
            "Unsupported floating point comparison `%s`",
            tok_to_string(op)
        );
    }
}

static bool back_end_get_int_imm(struct ir_node *node, int *value)
{
    if (node->type != IR_IMM) {
        return 0;
    }

    struct ir_imm *imm = node->ir;

    switch (imm->type) {
    case IMM_BOOL: *value = imm->imm.__bool; break;
    case IMM_CHAR: *value = imm->imm.__char; break;
    case IMM_INT:  *value = imm->imm.__int;  break;
    default: return 0;
    }

    return 1;
}

static int back_end_put_operand(struct ir_node *node, int depth)
{
    int reg = back_end_operand_reg(node, /*want_float=*/0);
    if (reg < 0) {
        reg = back_end_pool_reg(depth);
        back_end_put_expr(node, reg, depth);
    }
    return reg;
}

static int back_end_put_foperand(struct ir_node *node, int depth)
{
    int reg = back_end_operand_reg(node, /*want_float=*/1);
    if (reg < 0) {
        reg = back_end_fpool_reg(depth);
        back_end_put_fexpr(node, reg, depth);
    }
    return reg;
}

/* Both operands read the same value, so one load serves both. */
static bool back_end_same_sym(struct ir_node *a, struct ir_node *b)
{
    if (a->type != IR_SYM || b->type != IR_SYM) {
        return 0;
    }
    struct ir_sym *l = a->ir;
    struct ir_sym *r = b->ir;

    return l->idx == r->idx && l->deref == r->deref && l->addr_of == r->addr_of;
}

static void back_end_put_foperands(struct ir_bin *bin, int depth, int *l, int *r)
{
    *l = back_end_put_foperand(bin->lhs, depth);
    *r = back_end_same_sym(bin->lhs, bin->rhs)
        ? *l
        : back_end_put_foperand(bin->rhs, depth + 1);
}

static void back_end_put_bin_float(struct ir_bin *bin, int dst, int depth)
{
    int lhs = 0;
    int rhs = 0;

    back_end_put_foperands(bin, depth, &lhs, &rhs);
    back_end_put_f_cmp(bin->op, dst, lhs, rhs);
}

/* n for a value equal to 2^n, -1 otherwise. */
static int back_end_log2(int v)
{
    int n = 0;

    if (v <= 0 || (v & (v - 1))) {
        return -1;
    }
    while (v >>= 1) {
        ++n;
    }
    return n;
}

static bool back_end_tok_is_commutative(enum token_type op)
{
    switch (op) {
    case TOK_PLUS:
    case TOK_STAR:
    case TOK_BIT_AND:
    case TOK_BIT_OR:
    case TOK_XOR:
    case TOK_NEQ:
        return 1;
    default:
        return 0;
    }
}

/* Operations with a constant that have a cheaper form than
   loading the constant into a register. Returns 0, having
   emitted nothing, when there is none. */
static bool back_end_put_bin_imm(struct ir_bin *bin, int dst, int depth)
{
    struct ir_node *x     = bin->lhs;
    int             imm   = 0;
    int             add   = 0;
    int             shift = -1;
    enum { NONE, MOVE, ZERO, ADD, SHIFT, NOT_ZERO } form = NONE;

    if (!back_end_get_int_imm(bin->rhs, &imm)) {
        if (!back_end_tok_is_commutative(bin->op) ||
            !back_end_get_int_imm(bin->lhs, &imm)) {
            return 0;
        }
        x = bin->rhs;
    }
    /* Dropping anything else could lose a side effect. */
    if (x->type != IR_SYM) {
        return 0;
    }

    switch (bin->op) {
    case TOK_PLUS:
    case TOK_MINUS:
        if (imm == 0) {
            form = MOVE;
        } else if (bin->op == TOK_PLUS || imm != INT32_MIN) {
            add = bin->op == TOK_MINUS ? -imm : imm;
            form = back_end_native_imm_fits(add) ? ADD : NONE;
        }
        break;
    case TOK_STAR:
        shift = back_end_log2(imm);
        form = imm == 0   ? ZERO
             : imm == 1   ? MOVE
             : shift > 0  ? SHIFT
             : NONE;
        break;
    case TOK_SLASH:   form = imm == 1 ? MOVE : NONE; break;
    case TOK_BIT_AND: form = imm == 0 ? ZERO : NONE; break;
    case TOK_BIT_OR:
    case TOK_XOR:
    case TOK_SHL:
    case TOK_SHR:     form = imm == 0 ? MOVE : NONE; break;
    case TOK_NEQ:     form = imm == 0 ? NOT_ZERO : NONE; break;
    default:          break;
    }

    if (form == NONE) {
        return 0;
    }
    if (form == ZERO) {
        back_end_native_li(dst, 0);
        return 1;
    }

    int src = back_end_put_operand(x, depth);

    switch (form) {
    case MOVE:     back_end_mv(dst, src); break;
    case ADD:      back_end_native_addi(dst, src, add); break;
    case SHIFT:    back_end_native_slli(dst, src, shift); break;
    case NOT_ZERO: back_end_native_snez(dst, src); break;
    default:       break;
    }
    return 1;
}

static void back_end_put_bin_integral(struct ir_bin *bin, int dst, int depth)
{
    if (back_end_put_bin_imm(bin, dst, depth)) {
        return;
    }

    int lhs = back_end_put_operand(bin->lhs, depth);
    int rhs = lhs;

    if (!back_end_same_sym(bin->lhs, bin->rhs)) {
        rhs = back_end_operand_reg(bin->rhs, /*want_float=*/0);
        /* A comparison can take its right operand from `dst`,
           which saves a register and its save slot. */
        if (rhs < 0 && dst != lhs && back_end_tok_is_cmp(bin->op) &&
            bin->op != TOK_AND && bin->op != TOK_OR) {
            rhs = dst;
            back_end_put_expr(bin->rhs, rhs, depth + 1);
        } else if (rhs < 0) {
            rhs = back_end_put_operand(bin->rhs, depth + 1);
        }
    }

    back_end_put_bin_op(
        bin->op, dst, lhs, rhs,
        back_end_is_unsigned_expr(bin->lhs) || back_end_is_unsigned_expr(bin->rhs)
    );
}

static void back_end_put_array_addr(struct ir_bin *bin, int dst, int depth, int elem)
{
    struct ir_node *index = bin->rhs;
    int shift = 0;

    for (int i = elem; i > 1; i >>= 1) {
        ++shift;
    }
    if (index->type == IR_IMM) {
        int at = 0;
        back_end_get_int_imm(index, &at);
        back_end_put_array_base(bin->lhs, dst);

        if (at != 0) {
            back_end_native_addi(dst, dst, at * elem);
        }
        return;
    }

    int idx_reg = back_end_operand_reg(index, /*want_float=*/0);
    if (idx_reg < 0) {
        idx_reg = back_end_pool_reg(depth + 1);
        back_end_put_expr(index, idx_reg, depth + 1);
    }

    /* Writing the base to `dst` must not destroy the index. */
    if (shift > 0) {
        back_end_native_slli(back_end_reg_scratch, idx_reg, shift);
        idx_reg = back_end_reg_scratch;
    } else if (idx_reg == dst) {
        back_end_native_mv(back_end_reg_scratch, idx_reg);
        idx_reg = back_end_reg_scratch;
    }

    back_end_put_array_base(bin->lhs, dst);
    back_end_native_add(dst, dst, idx_reg);
}

static void back_end_put_bin(struct ir_bin *bin, int dst, int depth)
{
    int elem = bin->op == TOK_PLUS
        ? back_end_array_elem_of(bin->lhs)
        : 0;

    if (elem > 0) {
        back_end_put_array_addr(bin, dst, depth, elem);
        return;
    }

    if (back_end_is_float_expr(bin->lhs) || back_end_is_float_expr(bin->rhs)) {
        back_end_put_bin_float(bin, dst, depth);
    } else {
        back_end_put_bin_integral(bin, dst, depth);
    }
}

static void back_end_put_f_bin(struct ir_bin *bin, int fdst, int depth)
{
    int lhs = 0;
    int rhs = 0;

    back_end_put_foperands(bin, depth, &lhs, &rhs);
    back_end_put_f_bin_op(bin->op, fdst, lhs, rhs);
}

static void back_end_put_call(struct ir_fn_call *call)
{
    int             argc   = 0;
    int             fargc  = 0;
    struct ir_node *arg    = call->args;
    /* Call through pointer, which is the first argument. */
    struct ir_node *callee = call->name[0] == '\0' ? call->args : NULL;

    if (callee) {
        arg = arg->next;
    }

    /* Arguments, which do not fit into registers, are passed
       on stack, the first one at the lowest address. */
    static vector_t(struct ir_node *) stack_args;
    vector_clear(stack_args);

    /* Index of argument, variable arguments of float type are
       promoted to double (C11, 6.5.2.2). */
    back_end_fn_has_call = 1;
    while (arg) {
        bool is_float = back_end_is_float_expr(arg);
        int  dst      = 0;

        if (( is_float && fargc >= back_end_max_float_call_args) ||
            (!is_float && argc  >= back_end_max_call_args)) {
            vector_push_back(stack_args, arg);
            arg = arg->next;
            continue;
        }

        dst = is_float
            ? back_end_float_arg_reg(fargc)
            : back_end_arg_reg(argc);
        switch (arg->type) {
        case IR_IMM:
            if (is_float) {
                back_end_put_fimm(arg->ir, dst);
            } else {
                back_end_put_imm(arg->ir, dst);
            }
            break;
        case IR_SYM:
            if (is_float) {
                back_end_put_fsym(arg, dst);
            } else {
                back_end_put_sym(arg, dst);
            }
            break;
        default:
            weak_fatal_error(
                "Cannot pass `%s` as function argument",
                ir_type_to_string(arg->type)
            );
        }

        /* Parameter of type `float` gets single precision value,
           variable arguments are promoted to `double` already. */
        if (is_float && back_end_is_single_expr(arg)) {
            back_end_native_fcvt_s_d(dst, dst);
        }

        if (is_float) {
            ++fargc;
        } else {
            ++argc;
        }
        arg = arg->next;
    }

    /* Saving reads the registers only, so the arguments set up
       above are not disturbed, and neither is the return value
       by the reload. */
    back_end_spill_pool(/*callee_saved=*/0, back_end_fn_call_live);

    /* Stack arguments are written below the stack pointer, then
       it is moved, so that slots of the frame keep their offsets
       while arguments are computed. */
    int stack_argc  = (int) stack_args.count;
    int stack_bytes = back_end_align_to_16_bytes(stack_argc * 8);

    for (int i = 0; i < stack_argc; ++i) {
        if (back_end_is_float_expr(vector_at(stack_args, i))) {
            int tmp = back_end_fpool_reg(0);
            back_end_put_fexpr(vector_at(stack_args, i), tmp, 0);
            back_end_put_fstore(tmp, back_end_reg_sp, -stack_bytes + i * 8,
                                back_end_is_single_expr(vector_at(stack_args, i)));
            continue;
        }
        if (vector_at(stack_args, i)->type == IR_IMM) {
            back_end_put_imm(vector_at(stack_args, i)->ir, back_end_reg_scratch);
        } else {
            back_end_put_sym(vector_at(stack_args, i), back_end_reg_scratch);
        }
        back_end_native_sd(back_end_reg_scratch, back_end_reg_sp, -stack_bytes + i * 8);
    }
    if (stack_bytes > 0) {
        back_end_native_addi(back_end_reg_sp, back_end_reg_sp, -stack_bytes);
    }

    if (call->variadic) {
        back_end_native_vararg_fregs(fargc);
    }

    if (callee) {
        back_end_put_sym(callee, back_end_reg_scratch);
        back_end_native_call_reg(back_end_reg_scratch);
        if (stack_bytes > 0) {
            back_end_native_addi(back_end_reg_sp, back_end_reg_sp, stack_bytes);
        }
        back_end_reload_pool(/*callee_saved=*/0, back_end_fn_call_live);
        return;
    }

    struct back_end_call_fixup f = {
        .seek = back_end_seek(),
        .crc  = crc32_string(call->name)
    };
    strncpy(f.name, call->name, sizeof (f.name) - 1);
    vector_push_back(back_end_call_fixups, f);

    /* Patched once every function offset is known. */
    back_end_native_call(0);
    if (stack_bytes > 0) {
        back_end_native_addi(back_end_reg_sp, back_end_reg_sp, stack_bytes);
    }
    back_end_reload_pool(/*callee_saved=*/0, back_end_fn_call_live);
}

/* Indices of globals of the unit by hash of name. */
static hashmap_t back_end_globals_map;

static void back_end_index_globals()
{
    hashmap_reset(&back_end_globals_map, 256);
    /* The first one of equal hashes stays. */
    for (uint64_t i = back_end_unit ? back_end_unit->globals_count : 0; i-- > 0;) {
        hashmap_put(&back_end_globals_map, crc32_string(back_end_unit->globals[i].name), i);
    }
}

static struct ir_global *back_end_global(const char *name)
{
    bool     ok = 0;
    uint64_t i  = back_end_unit ? hashmap_get(&back_end_globals_map, crc32_string(name), &ok) : 0;

    if (!ok) {
        return NULL;
    }
    /* Next ones are looked through, if hashes collide. */
    for (; i < back_end_unit->globals_count; ++i) {
        struct ir_global *g = &back_end_unit->globals[i];
        if (!strcmp(g->name, name))
            return g;
    }
    return NULL;
}

/* Object with static storage, which is not visible
   outside of the unit. */
static bool back_end_global_is_local(const char *name)
{
    struct ir_global *g = back_end_global(name);
    return g && g->is_static;
}

bool back_end_is_va_object(const char *name)
{
    return !strcmp(name, IR_VA_REGS) || !strcmp(name, IR_VA_STACK) || !strcmp(name, IR_RET_ADDR);
}

static void back_end_put_addr(struct ir_addr *addr, int dst)
{
    /* Variable arguments of variadic function. */
    if (!strcmp(addr->name, IR_VA_REGS)) {
        back_end_native_addi(dst, back_end_reg_sp, back_end_va_regs_off);
        return;
    }
    if (!strcmp(addr->name, IR_VA_STACK)) {
        back_end_native_addi(
            dst, back_end_reg_sp,
            back_end_frame_size + back_end_incoming_args_off + back_end_va_named_stack
        );
        return;
    }

    /* It is right before arguments passed on stack. */
    if (!strcmp(addr->name, IR_RET_ADDR)) {
        back_end_native_addi(dst, back_end_reg_sp, back_end_frame_size + back_end_incoming_args_off - 8);
        return;
    }

    /* Thread-local object is at offset from thread pointer, which
       is known to the dynamic linker (initial-exec TLS model). */
    struct ir_global *g = back_end_global(addr->name);
    if (g && g->is_tls) {
        if (!back_end_relocatable)
            weak_fatal_error("Thread-local `%s` needs object file output", addr->name);

        back_end_native_ld_pcrel(dst);

        struct back_end_data_ref f = {
            .off = back_end_seek() - 4,
            .tls = 1
        };
        strncpy(f.sym, addr->name, sizeof (f.sym) - 1);
        vector_push_back(back_end_addr_fixups, f);

        back_end_native_add_tp(dst);
        return;
    }

    /* Object, which may be defined in other module, is
       accessed through global offset table. */
    bool got = back_end_relocatable && !back_end_global_is_local(addr->name);

    if (got)
        back_end_native_ld_pcrel(dst);
    else
        back_end_native_lea_pcrel(dst);

    struct back_end_data_ref f = {
        .off = back_end_seek() - 4,
        .got = got
    };
    strncpy(f.sym, addr->name, sizeof (f.sym) - 1);
    vector_push_back(back_end_addr_fixups, f);
}

/* Integer value, which is `unsigned long`. */
static bool back_end_is_u64_expr(struct ir_node *ir)
{
    if (ir->type != IR_SYM) {
        return 0;
    }

    struct ir_sym *sym = ir->ir;

    return !sym->addr_of && sym->type_info.dt == D_T_ULONG &&
           sym->type_info.ptr_depth == (sym->deref ? 1 : 0);
}

/* Floating point `body` converted to `unsigned long`. */
static void back_end_put_u64_of_float(struct ir_node *body, int dst)
{
    int tmp = back_end_fpool_reg(0);

    back_end_put_fexpr(body, tmp, 0);
    back_end_native_fcvt_lu_d(dst, tmp, back_end_fpool_zero_reg());
}

static void back_end_put_expr(struct ir_node *ir, int dst, int depth)
{
    /* Arithmetic as well: `(int) (a + b)`, folded by optimizer. */
    if (back_end_is_float_expr(ir)) {
        int tmp = back_end_fpool_reg(depth);

        back_end_put_fexpr(ir, tmp, depth);
        back_end_native_fcvt_l_d(dst, tmp);
        return;
    }

    switch (ir->type) {
    case IR_IMM: back_end_put_imm(ir->ir, dst); break;
    case IR_SYM: back_end_put_sym(ir, dst); break;
    case IR_BIN: back_end_put_bin(ir->ir, dst, depth); break;
    case IR_ADDR: back_end_put_addr(ir->ir, dst); break;
    case IR_FN_CALL:
        back_end_put_call(ir->ir);
        if (dst != back_end_return_reg()) {
            back_end_native_mv(dst, back_end_return_reg());
        }
        break;
    default:
        weak_fatal_error(
            "Cannot evaluate `%s` as an expression",
            ir_type_to_string(ir->type)
        );
    }
}

static void back_end_put_fexpr(struct ir_node *ir, int fdst, int depth)
{
    if (!back_end_is_float_expr(ir) && ir->type != IR_IMM) {
        int tmp = back_end_pool_reg(depth);

        back_end_put_expr(ir, tmp, depth);
        if (back_end_is_u64_expr(ir)) {
            back_end_native_fcvt_d_lu(fdst, tmp, back_end_fpool_zero_reg());
        } else {
            back_end_native_fcvt_d_l(fdst, tmp);
        }
        return;
    }

    switch (ir->type) {
    case IR_IMM: back_end_put_fimm(ir->ir, fdst); break;
    case IR_SYM: back_end_put_fsym(ir, fdst); break;
    case IR_BIN: back_end_put_f_bin(ir->ir, fdst, depth); break;
    case IR_FN_CALL:
        back_end_put_call(ir->ir);
        if (back_end_is_single_expr(ir)) {
            back_end_native_fcvt_d_s(fdst, back_end_float_return_reg());
        } else if (fdst != back_end_float_return_reg()) {
            back_end_native_fmv(fdst, back_end_float_return_reg());
        }
        break;
    default:
        weak_fatal_error(
            "Cannot evaluate `%s` as an expression",
            ir_type_to_string(ir->type)
        );
    }
}

/**********************************************
 ** Statements                               **
 **********************************************/

static void back_end_put_jmp_to(uint64_t instr_idx)
{
    struct back_end_jmp_fixup f = {
        .seek      = back_end_seek(),
        .instr_idx = instr_idx,
        .kind      = JMP_KIND_JMP
    };

    vector_push_back(back_end_jmp_fixups, f);
    back_end_native_jmp(0);
}

static void back_end_put_store_static_string(struct ir_sym *to, struct ir_string *s)
{
    int64_t  base  = back_end_offset_of(to->idx);
    uint64_t bytes = s->len + 1;
    uint64_t cap   = (uint64_t) back_end_sym_array_bytes[to->idx];
    uint64_t i     = 0;

    if (bytes > cap) {
        weak_fatal_error(
            "String literal of %lu bytes does not fit into `t%lu` (%lu bytes)",
            bytes, to->idx, cap
        );
    }

    while (i < bytes) {
        uint64_t chunk = bytes - i >= 4 ? 4 : 1;
        int32_t  word  = 0;

        for (uint64_t j = 0; j < chunk; ++j) {
            uint8_t  b     = (uint8_t) s->imm[i + j];
            uint64_t shift = back_end_little_endian ? j : chunk - 1 - j;

            word |= (int32_t) ((uint32_t) b << (shift * 8));
        }

        back_end_native_store_imm(word, back_end_reg_sp, (int) (base + i), (int) chunk);
        i += chunk;
    }
}

/* The value is already what a load of a `bytes` wide slot would
   give back, so the register needs no narrowing. */
static bool back_end_is_narrowed(struct ir_node *body, int bytes, bool to_unsigned)
{
    int imm = 0;

    if (back_end_yields_boolean(body)) {
        return 1;
    }
    if (back_end_get_int_imm(body, &imm)) {
        if (to_unsigned && bytes < 8) {
            return imm >= 0 && (bytes >= 4 || imm <= (bytes == 2 ? UINT16_MAX : UINT8_MAX));
        }
        return bytes >= 4 || (imm >= INT8_MIN && imm <= INT8_MAX);
    }
    if (body->type != IR_SYM) {
        return 0;
    }

    struct ir_sym *sym = body->ir;

    if (sym->addr_of || back_end_array_elem_of(body) || back_end_is_float_sym(sym)) {
        return 0;
    }
    int from = sym->deref
        ? (sym->type_info.ptr_depth > 1 ? 8 : (int) ir_type_size(sym->type_info.dt))
        : back_end_bytes_of(sym->idx);

    /* Signed value of the same size or narrower has to be
       zero-extended for unsigned destination, and vice versa. */
    if (to_unsigned != back_end_is_unsigned_expr(body) && from >= bytes && bytes < 8) {
        return 0;
    }
    if (to_unsigned && !back_end_is_unsigned_expr(body) && bytes < 8) {
        return 0;
    }

    /* 2 byte registers are never narrowed, see below. */
    return from != 2 && from <= bytes;
}

/* The variable itself lives in a register: the value is folded
   right into it, no memory traffic at all. A spilled variable
   gets the same treatment, with the IR_PUSH inserted by the
   allocator writing the register back to the stack slot
   afterwards. */
static void back_end_put_store_reg(struct ir_store *store, int to_reg, bool to_float)
{
    struct ir_sym *to = store->idx->ir;

    if (to_float) {
        back_end_put_fexpr(store->body, to_reg, 0);
        /* Variable of type `float` keeps value rounded to it. */
        if (back_end_is_single_sym(to) && !back_end_is_single_expr(store->body)) {
            back_end_native_fcvt_s_d(to_reg, to_reg);
            back_end_native_fcvt_d_s(to_reg, to_reg);
        }
        return;
    }

    if (to->type_info.dt == D_T_ULONG && to->type_info.ptr_depth == 0 &&
        back_end_is_float_expr(store->body)) {
        back_end_put_u64_of_float(store->body, to_reg);
        return;
    }

    back_end_put_expr(store->body, to_reg, 0);

    /* Memory keeps a 4 byte integer, so the register has to
       hold what a load of that slot would give back. */
    int  bytes       = back_end_bytes_of(to->idx);
    bool to_unsigned = back_end_sym_unsigned[to->idx];

    if (back_end_is_narrowed(store->body, bytes, to_unsigned)) {
        return;
    }
    if (bytes == 4) {
        to_unsigned ? back_end_native_zext_w(to_reg, to_reg) : back_end_native_sext_w(to_reg, to_reg);
    } else if (bytes == 2) {
        to_unsigned ? back_end_native_zext_h(to_reg, to_reg) : back_end_native_sext_h(to_reg, to_reg);
    } else if (bytes == 1 && to->type_info.dt == D_T_CHAR) {
        back_end_native_sext_b(to_reg, to_reg);
    } else if (bytes == 1 && to->type_info.dt == D_T_UCHAR) {
        back_end_native_zext_b(to_reg, to_reg);
    }
}

/* Register and offset addressing the destination in memory.
   `tmp` receives the pointer of a dereference when no register
   holds it yet. */
static void back_end_put_store_addr(struct ir_node *idx, int tmp, int *base, int *off)
{
    struct ir_sym *to  = idx->ir;
    int            reg = back_end_sym_hw_reg(idx);

    if (!to->deref) {
        *base = back_end_reg_sp;
        *off  = (int) back_end_offset_of(to->idx);
        return;
    }
    if (reg < 0) {
        reg = tmp;
        back_end_native_ld(reg, back_end_reg_sp, (int) back_end_offset_of(to->idx));
    }
    *base = reg;
    *off  = 0;
}

static void back_end_put_store_mem(struct ir_store *store, bool to_float)
{
    struct ir_sym *to    = store->idx->ir;
    int            bytes = 0;
    int            base  = 0;
    int            off   = 0;
    int            imm   = 0;
    bool           is_imm = 0;

    if (!to->deref) {
        bytes = back_end_bytes_of(to->idx);
    } else if (to->type_info.ptr_depth > 1) {
        bytes = 8;
    } else {
        bytes = (int) ir_type_size(to->type_info.dt);
    }

    /* A constant needs no register of its own. */
    if (to_float && store->body->type == IR_IMM && bytes == 4) {
        imm = back_end_fimm_single_bits(store->body->ir);
        is_imm = 1;
    } else if (!to_float) {
        is_imm = back_end_get_int_imm(store->body, &imm);
    }
    if (is_imm && (bytes == 4 || bytes == 1)) {
        back_end_put_store_addr(store->idx, back_end_pool_reg(0), &base, &off);
        back_end_native_store_imm(bytes == 1 ? imm & 0xFF : imm, base, off, bytes);
        return;
    }

    /* A value that already sits in a register is stored from
       there. */
    if (to_float) {
        int src = back_end_put_foperand(store->body, 0);
        back_end_put_store_addr(store->idx, back_end_reg_scratch, &base, &off);
        back_end_put_fstore(src, base, off, bytes == 4);
    } else {
        int src = 0;
        if (bytes == 8 && to->type_info.dt == D_T_ULONG &&
            back_end_is_float_expr(store->body)) {
            src = back_end_pool_reg(0);
            back_end_put_u64_of_float(store->body, src);
        } else {
            src = back_end_put_operand(store->body, 0);
        }
        int tmp = to->deref ? back_end_pool_reg(1) : 0;
        back_end_put_store_addr(store->idx, tmp, &base, &off);
        back_end_store_scalar(src, base, off, bytes);
    }
}

static void back_end_put_store(struct ir_store *store)
{
    if (store->body->type == IR_STRING) {
        if (store->idx->type != IR_SYM || !back_end_array_elem_of(store->idx)) {
            weak_fatal_error("String literal can be stored only to an array");
        }
        back_end_put_store_static_string(store->idx->ir, store->body->ir);
        return;
    }

    if (store->idx->type != IR_SYM) {
        weak_fatal_error(
            "Cannot store to `%s`",
            ir_type_to_string(store->idx->type)
        );
    }

    struct ir_sym *to       = store->idx->ir;
    int            to_reg   = back_end_sym_hw_reg(store->idx);
    /* Through a `float *` the pointee is a float too. */
    bool           to_float = data_type_is_float(to->type_info.dt) &&
                              to->type_info.ptr_depth <= (to->deref ? 1 : 0);

    if (to_reg >= 0 && !to->deref) {
        back_end_put_store_reg(store, to_reg, to_float);
    } else {
        back_end_put_store_mem(store, to_float);
    }
}

/**********************************************
 ** Spill & reload                           **
 **********************************************/

/* Both are produced by the register allocator and refer to the
   stack slot of a variable. */
static void back_end_put_spill(struct ir_push *push)
{
    int off = (int) back_end_offset_of(push->sym_idx);

    if (push->is_float) {
        back_end_put_fstore(back_end_hw_freg(push->reg), back_end_reg_sp, off,
                            back_end_bytes_of(push->sym_idx) == 4);
    } else {
        back_end_store_scalar(
            back_end_hw_reg(push->reg), back_end_reg_sp, off,
            back_end_bytes_of(push->sym_idx)
        );
    }
}

static void back_end_put_reload(struct ir_pop *pop)
{
    int off = (int) back_end_offset_of(pop->sym_idx);

    if (pop->is_float) {
        back_end_put_fload(back_end_hw_freg(pop->reg), back_end_reg_sp, off,
                           back_end_bytes_of(pop->sym_idx) == 4);
    } else {
        back_end_load_scalar(
            back_end_hw_reg(pop->reg), back_end_reg_sp, off,
            back_end_bytes_of(pop->sym_idx),
            back_end_sym_unsigned[pop->sym_idx]
        );
    }
}

/* Whether evaluating `n` reads the stack slot of `idx`. */
static bool back_end_reads_slot(struct ir_node *ir, uint64_t idx)
{
    if (!ir) {
        return 0;
    }

    switch (ir->type) {
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;
        return sym->idx == idx &&
            (ir->claimed_reg == IR_NO_CLAIMED_REG || sym->addr_of);
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        return back_end_reads_slot(bin->lhs, idx) ||
               back_end_reads_slot(bin->rhs, idx);
    }
    case IR_STORE: {
        struct ir_store *store = ir->ir;
        if (store->idx->type == IR_SYM &&
            ((struct ir_sym *) store->idx->ir)->deref &&
            back_end_reads_slot(store->idx, idx)) {
            return 1;
        }
        return back_end_reads_slot(store->body, idx);
    }
    case IR_COND:
        return back_end_reads_slot(((struct ir_cond *) ir->ir)->cond, idx);
    case IR_RET:
        return back_end_reads_slot(((struct ir_ret *) ir->ir)->body, idx);
    case IR_FN_CALL:
        for (struct ir_node *a = ((struct ir_fn_call *) ir->ir)->args; a; a = a->next) {
            if (back_end_reads_slot(a, idx)) {
                return 1;
            }
        }
        return 0;
    default:
        return 0;
    }
}

/* The reload following a spill, if it can take the value from
   the spilled register instead of memory. Other reloads may come
   first: the move is emitted ahead of them. */
static struct ir_node *back_end_forwarded_reload(struct ir_node *ir)
{
    struct ir_push *push = ir->ir;
    struct ir_node *next = ir->next;
    struct ir_node *stmt = ir->next;

    while (next && next->type == IR_POP &&
           ((struct ir_pop *) next->ir)->sym_idx != push->sym_idx) {
        next = next->next;
    }
    if (!next || next->type != IR_POP) {
        return NULL;
    }
    struct ir_pop *pop = next->ir;

    if (pop->is_float != push->is_float) {
        return NULL;
    }
    /* No earlier reload may overwrite the moved value. */
    for (struct ir_node *it = ir->next; it != next; it = it->next) {
        struct ir_pop *other = it->ir;
        if (other->reg == pop->reg && other->is_float == pop->is_float) {
            return NULL;
        }
    }
    /* A narrow load also extends the value, a move does not. */
    if (!push->is_float && back_end_bytes_of(push->sym_idx) < 4) {
        return NULL;
    }
    /* Jumps to a statement land on its first reload, and then the
       value is only in memory. */
    while (stmt && (stmt->type == IR_PUSH || stmt->type == IR_POP)) {
        stmt = stmt->next;
    }
    if (!stmt || stmt->instr_idx >= back_end_max_instrs || back_end_target[stmt->instr_idx]) {
        return NULL;
    }
    return next;
}

/* Whether anything besides `forwarded` reads the slot. */
static bool back_end_slot_needed(uint64_t idx, struct ir_node *forwarded)
{
    for (struct ir_node *it = back_end_fn_body; it; it = it->next) {
        if (it->type == IR_POP) {
            if (it != forwarded && ((struct ir_pop *) it->ir)->sym_idx == idx) {
                return 1;
            }
        } else if (back_end_reads_slot(it, idx)) {
            return 1;
        }
    }
    return 0;
}

static void back_end_put_forward(struct ir_push *push, struct ir_pop *pop)
{
    if (pop->reg == push->reg) {
        return;
    }
    if (push->is_float) {
        back_end_native_fmv(back_end_hw_freg(pop->reg), back_end_hw_freg(push->reg));
    } else {
        back_end_native_mv(back_end_hw_reg(pop->reg), back_end_hw_reg(push->reg));
    }
}

static void back_end_put_epilogue()
{
    back_end_reload_pool(/*callee_saved=*/1, back_end_live_all);
    back_end_native_epilogue(back_end_frame_size, back_end_fn_has_call);
    back_end_native_ret();
}

static bool back_end_epilogue_small()
{
    uint64_t at    = back_end_seek();
    uint64_t bytes = 0;

    back_end_put_epilogue();
    bytes = back_end_seek() - at;
    back_end_seek_set(at);

    return bytes <= 3 * (uint64_t) back_end_jmp_size();
}

static void back_end_put_ret(struct ir_node *ir, bool tail)
{
    struct ir_ret *ret = ir->ir;
    if (ret->body && data_type_is_float(back_end_fn_ret_type) && back_end_fn_ret_ptr_depth == 0) {
        back_end_put_fexpr(ret->body, back_end_float_return_reg(), 0);
        if (back_end_fn_ret_type == D_T_FLOAT) {
            back_end_native_fcvt_s_d(back_end_float_return_reg(), back_end_float_return_reg());
        }
    } else if (ret->body) {
        back_end_put_expr(ret->body, back_end_return_reg(), 0);
    }
    if (tail || back_end_epilogue_small()) {
        if (tail) {
            back_end_fn_epilogue = (int64_t) back_end_seek();
            back_end_map_add(BACK_END_MAP_EPILOGUE, 0, back_end_seek());
        }
        back_end_put_epilogue();
        return;
    }
    vector_push_back(back_end_epi_fixups, back_end_seek());
    back_end_native_jmp(0);
}

/* The IR states a condition as `<expr> != 0`, which is what a
   branch on a register being (non)zero tests anyway. */
static struct ir_node *back_end_fold_ne_zero(struct ir_node *cond)
{
    if (cond->type != IR_BIN) {
        return cond;
    }

    struct ir_bin *bin = cond->ir;
    if (bin->op != TOK_NEQ || bin->rhs->type != IR_IMM) {
        return cond;
    }

    struct ir_imm *imm = bin->rhs->ir;

    switch (imm->type) {
    case IMM_BOOL: if (imm->imm.__bool) { return cond; } break;
    case IMM_CHAR: if (imm->imm.__char) { return cond; } break;
    case IMM_INT:  if (imm->imm.__int)  { return cond; } break;
    default:
        /* A floating point operand needs a real comparison. */
        return cond;
    }

    if (back_end_is_float_expr(bin->lhs)) {
        return cond;
    }

    return bin->lhs;
}

static void back_end_mark(bool *set, struct ir_node *ir, bool *changed)
{
    if (ir->instr_idx < back_end_max_instrs && !set[ir->instr_idx]) {
        set[ir->instr_idx] = 1;
        *changed = 1;
    }
}

static bool back_end_stmt_live(struct ir_node *ir)
{
    return ir->instr_idx >= back_end_max_instrs || back_end_live[ir->instr_idx];
}

static bool back_end_node_live(struct ir_node *ir, bool prev_live)
{
    if (ir->type == IR_PUSH) {
        return prev_live;
    }
    if (ir->type == IR_POP) {
        while (ir && (ir->type == IR_PUSH || ir->type == IR_POP)) {
            ir = ir->next;
        }
        return ir && back_end_stmt_live(ir);
    }
    return back_end_stmt_live(ir);
}

static bool back_end_is_nop(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_ALLOCA:
    case IR_ALLOCA_ARRAY:
    case IR_TYPE_DECL:
    case IR_FN_DECL:
    case IR_PHI:
        return 1;
    default:
        return 0;
    }
}

/* This potentially could be shortened or removed
   when IR optimizers would become more stable. */
static void back_end_analyze(struct ir_fn_decl *fn)
{
    bool changed = 1;
    memset(back_end_live,   0, back_end_max_instrs * sizeof (*back_end_live));
    memset(back_end_target, 0, back_end_max_instrs * sizeof (*back_end_target));
    while (changed) {
        bool flow = 1;
        changed = 0;
        for (struct ir_node *it = fn->body; it; it = it->next) {
            if (it->type == IR_PUSH || it->type == IR_POP) {
                continue;
            }
            if (flow) {
                back_end_mark(back_end_live, it, &changed);
            }
            flow = back_end_stmt_live(it);
            if (!flow) {
                continue;
            }
            if (it->type == IR_COND) {
                back_end_mark(back_end_live, ((struct ir_cond *) it->ir)->target, &changed);
            }
            if (it->type == IR_JUMP) {
                back_end_mark(back_end_live, ((struct ir_jump *) it->ir)->target, &changed);
            }
            if (it->type == IR_RET || it->type == IR_JUMP) {
                flow = 0;
            }
        }
    }
    for (struct ir_node *it = fn->body; it; it = it->next) {
        if (it->type == IR_PUSH || it->type == IR_POP || !back_end_stmt_live(it)) {
            continue;
        }
        if (it->type == IR_COND) {
            back_end_mark(back_end_target, ((struct ir_cond *) it->ir)->target, &changed);
        }
        if (it->type == IR_JUMP) {
            back_end_mark(back_end_target, ((struct ir_jump *) it->ir)->target, &changed);
        }
    }
}

/**********************************************
 ** Liveness across calls                    **
 **********************************************/

static uint64_t back_end_reg_bit(int reg, bool is_float)
{
    return (uint64_t) 1 << (reg + (is_float ? 32 : 0));
}

static uint64_t back_end_reg_uses(struct ir_node *ir)
{
    uint64_t set = 0;

    if (!ir) {
        return 0;
    }

    switch (ir->type) {
    case IR_SYM:
        if (ir->claimed_reg != IR_NO_CLAIMED_REG) {
            struct ir_sym *sym = ir->ir;
            set = back_end_reg_bit(ir->claimed_reg, back_end_var_in_float_reg(sym->idx));
        }
        break;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        set = back_end_reg_uses(bin->lhs) | back_end_reg_uses(bin->rhs);
        break;
    }
    case IR_STORE: {
        struct ir_store *store = ir->ir;
        set = back_end_reg_uses(store->body);
        /* A dereference reads the pointer. */
        if (store->idx->type == IR_SYM && ((struct ir_sym *) store->idx->ir)->deref) {
            set |= back_end_reg_uses(store->idx);
        }
        break;
    }
    case IR_COND:
        return back_end_reg_uses(((struct ir_cond *) ir->ir)->cond);
    case IR_RET:
        return back_end_reg_uses(((struct ir_ret *) ir->ir)->body);
    case IR_FN_CALL:
        for (struct ir_node *a = ((struct ir_fn_call *) ir->ir)->args; a; a = a->next) {
            set |= back_end_reg_uses(a);
        }
        break;
    case IR_PUSH: {
        struct ir_push *push = ir->ir;
        return back_end_reg_bit(push->reg, push->is_float);
    }
    default:
        break;
    }

    return set;
}

static uint64_t back_end_reg_defs(struct ir_node *ir)
{
    if (ir->type == IR_POP) {
        struct ir_pop *pop = ir->ir;
        return back_end_reg_bit(pop->reg, pop->is_float);
    }
    if (ir->type == IR_STORE) {
        struct ir_node *idx = ((struct ir_store *) ir->ir)->idx;

        if (idx->type == IR_SYM && idx->claimed_reg != IR_NO_CLAIMED_REG) {
            struct ir_sym *sym = idx->ir;
            if (!sym->deref && !sym->addr_of) {
                return back_end_reg_bit(idx->claimed_reg, back_end_var_in_float_reg(sym->idx));
            }
        }
    }
    return 0;
}

static bool back_end_has_call(struct ir_node *ir)
{
    if (!ir) {
        return 0;
    }

    switch (ir->type) {
    case IR_FN_CALL: return 1;
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        return back_end_has_call(bin->lhs) || back_end_has_call(bin->rhs);
    }
    case IR_STORE: return back_end_has_call(((struct ir_store *) ir->ir)->body);
    case IR_COND:  return back_end_has_call(((struct ir_cond *) ir->ir)->cond);
    case IR_RET:   return back_end_has_call(((struct ir_ret *) ir->ir)->body);
    default:       return 0;
    }
}

/* The call is the whole value of the statement, so nothing is
   computed before it that is needed after it. */
static bool back_end_call_is_plain(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_FN_CALL: return 1;
    case IR_STORE:   return ((struct ir_store *) ir->ir)->body->type == IR_FN_CALL;
    case IR_RET:     return ((struct ir_ret *)   ir->ir)->body->type == IR_FN_CALL;
    default:         return 0;
    }
}

/* Jump to statement lands at the first reload of it. */
static void back_end_find_flow_pos()
{
    int64_t reload = -1;

    memset(back_end_flow_pos, 0xFF, back_end_max_instrs * sizeof (*back_end_flow_pos));

    vector_foreach(back_end_flow, i) {
        struct ir_node *ir = vector_at(back_end_flow, i).node;

        if (ir->type == IR_POP) {
            if (reload < 0) {
                reload = (int64_t) i;
            }
        } else if (ir->type != IR_PUSH) {
            if (back_end_flow_pos[ir->instr_idx] < 0) {
                back_end_flow_pos[ir->instr_idx] = reload < 0 ? (int64_t) i : reload;
            }
            reload = -1;
        }
    }
}

/* Live set where a jump to `instr_idx` lands. */
static uint64_t back_end_live_at(uint64_t instr_idx)
{
    int64_t pos = instr_idx < back_end_max_instrs ? back_end_flow_pos[instr_idx] : -1;
    return pos < 0 ? 0 : vector_at(back_end_flow, pos).live_in;
}

static uint64_t back_end_live_out(uint64_t i)
{
    struct ir_node *ir   = vector_at(back_end_flow, i).node;
    uint64_t        next = i + 1 < back_end_flow.count
        ? vector_at(back_end_flow, i + 1).live_in
        : 0;

    switch (ir->type) {
    case IR_RET:  return 0;
    case IR_JUMP: return back_end_live_at(((struct ir_jump *) ir->ir)->target->instr_idx);
    case IR_COND: return next | back_end_live_at(((struct ir_cond *) ir->ir)->target->instr_idx);
    default:      return next;
    }
}

/* Finds what each call has to preserve: the registers whose
   values are read after it returns. */
static void back_end_analyze_calls(struct ir_fn_decl *fn)
{
    bool prev_live = 1;
    bool changed   = 1;

    vector_clear(back_end_flow);
    for (struct ir_node *it = fn->body; it; it = it->next) {
        bool live = back_end_node_live(it, prev_live);
        if (it->type != IR_PUSH && it->type != IR_POP) {
            prev_live = live;
        }
        if (live) {
            struct back_end_flow_node f = { .node = it };
            vector_push_back(back_end_flow, f);
        }
    }
    back_end_find_flow_pos();

    while (changed) {
        changed = 0;
        for (uint64_t i = back_end_flow.count; i-- > 0;) {
            struct ir_node *ir = vector_at(back_end_flow, i).node;
            uint64_t        in = back_end_reg_uses(ir) |
                (back_end_live_out(i) & ~back_end_reg_defs(ir));

            if (in != vector_at(back_end_flow, i).live_in) {
                vector_at(back_end_flow, i).live_in = in;
                changed = 1;
            }
        }
    }

    memset(back_end_call_live, 0, back_end_max_instrs * sizeof (*back_end_call_live));
    back_end_call_live_any = 0;

    vector_foreach(back_end_flow, i) {
        struct ir_node *ir     = vector_at(back_end_flow, i).node;
        uint64_t        across = back_end_live_all;

        if (!back_end_has_call(ir)) {
            continue;
        }
        if (back_end_call_is_plain(ir)) {
            across = back_end_live_out(i) & ~back_end_reg_defs(ir);
            /* `*p = f()` reads `p` once `f` has returned. */
            if (ir->type == IR_STORE) {
                struct ir_node *idx = ((struct ir_store *) ir->ir)->idx;
                if (idx->type == IR_SYM && ((struct ir_sym *) idx->ir)->deref) {
                    across |= back_end_reg_uses(idx);
                }
            }
        }
        if (ir->instr_idx < back_end_max_instrs) {
            back_end_call_live[ir->instr_idx] = across;
        } else {
            across = back_end_live_all;
        }
        back_end_call_live_any |= across;
    }
}

static bool back_end_falls_to(struct ir_node *from, struct ir_node *to)
{
    for (struct ir_node *ir = from->next; ir; ir = ir->next) {
        if (ir == to) {
            return 1;
        }
        if (ir->type == IR_PUSH) {
            return 0;
        }
        if (ir->type == IR_POP || !back_end_stmt_live(ir) || back_end_is_nop(ir)) {
            continue;
        }
        return 0;
    }
    return 0;
}

static struct ir_jump *back_end_merge_jump(struct ir_node *ir)
{
    struct ir_cond *cond = ir->ir;
    struct ir_node *next = ir->next;
    if (!next || next->type != IR_JUMP) {
        return NULL;
    }
    if (next->instr_idx >= back_end_max_instrs || back_end_target[next->instr_idx]) {
        return NULL;
    }
    return back_end_falls_to(next, cond->target) ? next->ir : NULL;
}

static void back_end_put_jmp_kind(struct back_end_jmp_fixup *f, int off)
{
    switch (f->kind) {
    case JMP_KIND_JMP:
        back_end_native_jmp(off);
        break;
    case JMP_KIND_BR_SHORT:
        if (f->zero) {
            back_end_native_beqz(f->reg, off);
        } else {
            back_end_native_bnez(f->reg, off);
        }
        break;
    case JMP_KIND_BR_FAR:
        if (f->zero) {
            back_end_native_beqz_far(f->reg, off);
        } else {
            back_end_native_bnez_far(f->reg, off);
        }
        break;
    default:
        weak_unreachable("Unknown jump kind (numeric: %d)", f->kind);
    }
}

static bool back_end_is_short_br(int idx)
{
    return (uint64_t) idx < back_end_max_instrs && back_end_short_br[idx];
}

static void back_end_put_branch(int reg, bool when_zero, struct ir_node *target)
{
    struct back_end_jmp_fixup f = {
        .seek      = back_end_seek(),
        .instr_idx = target->instr_idx,
        .reg       = reg,
        .br_idx    = back_end_br_count++,
        .zero      = when_zero,
    };
    f.kind = back_end_is_short_br(f.br_idx) ? JMP_KIND_BR_SHORT : JMP_KIND_BR_FAR;
    vector_push_back(back_end_jmp_fixups, f);

    back_end_put_jmp_kind(&f, 0);
}

static void back_end_put_cond(struct ir_cond *cond, struct ir_jump *merged)
{
    struct ir_node *test = back_end_fold_ne_zero(cond->cond);
    int             reg  = back_end_operand_reg(test, /*want_float=*/0);
    if (reg < 0) {
        reg = back_end_pool_reg(0);
        back_end_put_expr(test, reg, 0);
    }
    if (merged) {
        back_end_put_branch(reg, 1, merged->target);
    } else {
        back_end_put_branch(reg, 0, cond->target);
    }
}

static void back_end_put_instr(struct ir_node *ir)
{
    switch (ir->type) {
    /* Stack space for those is reserved in the prologue. */
    case IR_ALLOCA:
    case IR_ALLOCA_ARRAY:
    case IR_TYPE_DECL:
    case IR_FN_DECL:
    case IR_PHI:
        break;
    case IR_STORE:   back_end_put_store(ir->ir); break;
    case IR_PUSH:    back_end_put_spill(ir->ir); break;
    case IR_POP:     back_end_put_reload(ir->ir); break;
    case IR_RET:     back_end_put_ret(ir, /*tail=*/ir == back_end_fn_last_stmt); break;
    case IR_COND:    back_end_put_cond(ir->ir, NULL); break;
    case IR_FN_CALL: back_end_put_call(ir->ir); break;
    case IR_BIN:     back_end_put_expr(ir, back_end_pool_reg(0), 0); break;
    case IR_JUMP: {
        struct ir_jump *jmp = ir->ir;
        if (!back_end_falls_to(ir, jmp->target)) {
            back_end_put_jmp_to(jmp->target->instr_idx);
        }
        break;
    }
    default:
        weak_fatal_error(
            "Unsupported IR statement `%s`",
            ir_type_to_string(ir->type)
        );
    }
}

/**********************************************
 ** Functions                                **
 **********************************************/

static void back_end_apply_jmp_fixups()
{
    uint64_t end = back_end_seek();
    vector_foreach(back_end_jmp_fixups, i) {
        struct back_end_jmp_fixup *f  = &vector_at(back_end_jmp_fixups, i);
        if (f->instr_idx >= back_end_max_instrs || back_end_instr_off[f->instr_idx] < 0) {
            weak_fatal_error("Jump to unknown instruction %lu", f->instr_idx);
        }
        int64_t to = back_end_instr_off[f->instr_idx] - (int64_t) f->seek;
        if (f->kind == JMP_KIND_BR_SHORT &&
            (to < back_end_branch_min_off || to > back_end_branch_max_off)) {
            weak_fatal_error("Branch to instruction %lu is out of reach", f->instr_idx);
        }
        back_end_seek_set(f->seek);
        back_end_put_jmp_kind(f, (int) to);
    }
    back_end_seek_set(end);
    vector_clear(back_end_jmp_fixups);
}

static void back_end_relax()
{
    vector_foreach(back_end_jmp_fixups, i) {
        struct back_end_jmp_fixup *f = &vector_at(back_end_jmp_fixups, i);
        if (f->kind != JMP_KIND_BR_FAR || (uint64_t) f->br_idx >= back_end_max_instrs) {
            continue;
        }
        if (f->instr_idx >= back_end_max_instrs || back_end_instr_off[f->instr_idx] < 0) {
            continue;
        }
        int64_t d = back_end_instr_off[f->instr_idx] - (int64_t) f->seek;
        back_end_short_br[f->br_idx] = d >= back_end_branch_min_off && d <= back_end_branch_max_off;
    }
}

static bool back_end_control_flow_ends()
{
    if (!back_end_fn_last_stmt) {
        return 0;
    }
    return back_end_fn_last_stmt->type == IR_RET || back_end_fn_last_stmt->type == IR_JUMP;
}

static struct ir_node *back_end_last_stmt_of(struct ir_fn_decl *fn)
{
    struct ir_node *last = NULL;

    for (struct ir_node *it = fn->body; it; it = it->next) {
        if (it->type != IR_PUSH && it->type != IR_POP && back_end_stmt_live(it)) {
            last = it;
        }
    }

    return last;
}

static void back_end_apply_epi_fixups()
{
    uint64_t end = back_end_seek();

    vector_foreach(back_end_epi_fixups, i) {
        uint64_t seek = vector_at(back_end_epi_fixups, i);

        back_end_seek_set(seek);
        back_end_native_jmp((int) (back_end_fn_epilogue - (int64_t) seek));
    }

    back_end_seek_set(end);
    vector_clear(back_end_epi_fixups);
}

static void back_end_put_fn_code(struct ir_fn_decl *fn)
{
    int     argc    = 0;
    int     f_argc  = 0;
    /* Arguments passed on stack, integer and floating point. */
    int     stack_idx = 0;
    int64_t pending = -1;

    back_end_map_add(BACK_END_MAP_PROLOGUE, 0, back_end_seek());
    back_end_native_prologue(back_end_frame_size, back_end_fn_has_call);

    /* Registers, which carry variable arguments, are saved
       before anything touches them. */
    if (back_end_fn_variadic) {
        for (int i = 0; i < back_end_max_call_args; ++i) {
            back_end_native_sd(back_end_arg_reg(i), back_end_reg_sp, back_end_va_regs_off + i * 8);
        }
        /* Floating point ones follow, 16 bytes each, as va_arg()
           of prelude expects. */
        for (int i = 0; i < back_end_max_float_call_args; ++i) {
            back_end_native_fsd(
                back_end_float_arg_reg(i), back_end_reg_sp,
                back_end_va_regs_off + back_end_max_call_args * 8 + i * 16
            );
        }
    }

    back_end_spill_pool(/*callee_saved=*/1, back_end_live_all);

    /* Move incoming arguments to their stack slots. */
    for (struct ir_node *it = fn->args; it; it = it->next) {
        struct ir_alloca *a = it->ir;
        bool is_float = data_type_is_float(a->dt) && a->ptr_depth == 0;
        bool single   = a->dt == D_T_FLOAT;

        /* The argument got a register of its own, so it never
           has to touch its stack slot. */
        /* Argument passed on stack is loaded through scratch
           register. */
        /* Floating point argument passed on stack. */
        if (is_float && f_argc >= back_end_max_float_call_args) {
            int from = back_end_frame_size + back_end_incoming_args_off + stack_idx++ * 8;

            if (it->claimed_reg != IR_NO_CLAIMED_REG) {
                back_end_put_fload(back_end_hw_freg(it->claimed_reg), back_end_reg_sp, from, single);
            } else {
                int tmp = back_end_fpool_zero_reg();
                int to  = (int) back_end_offset_of(a->idx);
                if (single) {
                    back_end_native_flw(tmp, back_end_reg_sp, from);
                    back_end_native_fsw(tmp, back_end_reg_sp, to);
                } else {
                    back_end_native_fld(tmp, back_end_reg_sp, from);
                    back_end_native_fsd(tmp, back_end_reg_sp, to);
                }
            }
            ++f_argc;
            continue;
        }

        if (!is_float && argc >= back_end_max_call_args) {
            int from = back_end_frame_size + back_end_incoming_args_off + stack_idx++ * 8;
            int to   = it->claimed_reg != IR_NO_CLAIMED_REG
                ? back_end_hw_reg(it->claimed_reg)
                : back_end_reg_scratch;

            back_end_native_ld(to, back_end_reg_sp, from);
            if (a->ptr_depth == 0 && (data_type_is_integral(a->dt) || a->dt == D_T_BOOL)) {
                back_end_put_extend(to, a->dt);
            }
            if (it->claimed_reg == IR_NO_CLAIMED_REG) {
                back_end_store_scalar(
                    to,
                    back_end_reg_sp,
                    (int) back_end_offset_of(a->idx),
                    back_end_bytes_of(a->idx)
                );
            }
            ++argc;
            continue;
        }

        if (it->claimed_reg != IR_NO_CLAIMED_REG) {
            if (is_float) {
                if (single) {
                    back_end_native_fcvt_d_s(
                        back_end_hw_freg(it->claimed_reg),
                        back_end_float_arg_reg(f_argc)
                    );
                } else {
                    back_end_native_fmv(
                        back_end_hw_freg(it->claimed_reg),
                        back_end_float_arg_reg(f_argc)
                    );
                }
                ++f_argc;
            } else {
                back_end_native_mv(
                    back_end_hw_reg(it->claimed_reg),
                    back_end_arg_reg(argc)
                );
                /* Caller may leave upper bits undefined. */
                if (a->ptr_depth == 0 && (data_type_is_integral(a->dt) || a->dt == D_T_BOOL))
                    back_end_put_extend(back_end_hw_reg(it->claimed_reg), a->dt);
                ++argc;
            }
            continue;
        }

        if (is_float) {
            /* Single precision argument is stored as is. */
            if (single) {
                back_end_native_fsw(
                    back_end_float_arg_reg(f_argc),
                    back_end_reg_sp,
                    (int) back_end_offset_of(a->idx)
                );
            } else {
                back_end_native_fsd(
                    back_end_float_arg_reg(f_argc),
                    back_end_reg_sp,
                    (int) back_end_offset_of(a->idx)
                );
            }
            ++f_argc;
            continue;
        }

        back_end_store_scalar(
            back_end_arg_reg(argc),
            back_end_reg_sp,
            (int) back_end_offset_of(a->idx),
            back_end_bytes_of(a->idx)
        );
        ++argc;
    }

    bool prev_live = 1;
    struct ir_node *forwarded = NULL; /* Reload already done. */
    for (struct ir_node *it = fn->body; it; it = it->next) {
        bool live = back_end_node_live(it, prev_live);
        struct ir_jump *merged = NULL;
        if (it->type != IR_PUSH && it->type != IR_POP) {
            prev_live = live;
        }
        struct ir_node *reload = NULL;
        if (!live || it == forwarded) {
            continue;
        }
        if (it->type == IR_PUSH && (reload = back_end_forwarded_reload(it))) {
            struct ir_push *push = it->ir;
            if (back_end_slot_needed(push->sym_idx, reload)) {
                back_end_put_spill(push);
            }
            /* Like a reload, the move belongs to the statement. */
            pending = (int64_t) back_end_seek();
            back_end_put_forward(push, reload->ir);
            forwarded = reload;
            continue;
        }
        if (it->type == IR_POP) {
            if (pending < 0) {
                pending = (int64_t) back_end_seek();
            }
        } else if (it->type != IR_PUSH) {
            if (it->instr_idx < back_end_max_instrs) {
                back_end_instr_off[it->instr_idx] = pending < 0 ? (int64_t) back_end_seek() : pending;
                /* Reloads before a statement belong to it. */
                back_end_map_add(BACK_END_MAP_INSTR, it->instr_idx, (uint64_t) back_end_instr_off[it->instr_idx]);
            }
            pending = -1;
            back_end_fn_call_live = it->instr_idx < back_end_max_instrs
                ? back_end_call_live[it->instr_idx]
                : back_end_live_all;
        }
        if (it->type == IR_COND && (merged = back_end_merge_jump(it))) {
            back_end_put_cond(it->ir, merged);
            it = it->next;
            continue;
        }
        back_end_put_instr(it);
    }

    /* A fallthrough return is needed by void functions and by
       functions whose last statement is not `ret`. It doubles as
       the shared epilogue the other returns jump to. */
    if (!back_end_control_flow_ends() || back_end_epi_fixups.count > 0) {
        if (back_end_fn_epilogue < 0) {
            back_end_fn_epilogue = (int64_t) back_end_seek();
            back_end_map_add(BACK_END_MAP_EPILOGUE, 0, back_end_seek());
            back_end_put_epilogue();
        }
    }

    back_end_apply_epi_fixups();
    back_end_map_add(BACK_END_MAP_END, 0, back_end_seek());
}

static void back_end_gen_pass(struct ir_fn_decl *fn)
{
    uint64_t locals = 0;
    back_end_save_area = back_end_assign_saves();
    memset(back_end_sym_off,         0xFF, back_end_max_symbols * sizeof (*back_end_sym_off));
    memset(back_end_sym_bytes,       0,    back_end_max_symbols * sizeof (*back_end_sym_bytes));
    memset(back_end_sym_unsigned,    0,    back_end_max_symbols * sizeof (*back_end_sym_unsigned));
    memset(back_end_sym_elem,        0,    back_end_max_symbols * sizeof (*back_end_sym_elem));
    memset(back_end_sym_array_bytes, 0,    back_end_max_symbols * sizeof (*back_end_sym_array_bytes));
    memset(back_end_instr_off,       0xFF, back_end_max_instrs * sizeof (*back_end_instr_off));
    locals = back_end_assign_slots(fn);
    back_end_va_regs_off = back_end_save_area + (int) locals;
    if (back_end_fn_variadic) {
        locals += back_end_max_call_args * 8 + back_end_max_float_call_args * 16;
    }
    back_end_frame_size  = back_end_native_frame_size(back_end_save_area + (int) locals, back_end_fn_has_call);
    back_end_fn_epilogue = -1;
    back_end_br_count    = 0;
    vector_clear(back_end_epi_fixups);
    back_end_put_fn_code(fn);
}

static void *back_end_grow_table(void *table, uint64_t count, uint64_t size)
{
    void *grown = weak_realloc(table, count * size);
    memset(grown, 0, count * size);
    return grown;
}

static uint64_t back_end_table_size(uint64_t capacity, uint64_t need)
{
    capacity = capacity ? capacity : back_end_min_table;
    while (capacity < need) {
        capacity *= 2;
    }
    return capacity;
}

/* Make tables large enough for all variables and instructions
   of function. */
static void back_end_reserve_tables(struct ir_fn_decl *fn)
{
    static uint64_t symbols_capacity;
    static uint64_t instrs_capacity;
    uint64_t        symbols = back_end_min_table;
    uint64_t        instrs  = back_end_min_table;
    struct ir_node *lists[] = { fn->args, fn->body };

    for (uint64_t i = 0; i < 2; ++i) {
        for (struct ir_node *it = lists[i]; it; it = it->next) {
            uint64_t idx = 0;
            if (it->type == IR_ALLOCA) {
                idx = ((struct ir_alloca *) it->ir)->idx;
            } else if (it->type == IR_ALLOCA_ARRAY) {
                idx = ((struct ir_alloca_array *) it->ir)->idx;
            }
            symbols = idx >= symbols ? idx + 1 : symbols;
            instrs  = it->instr_idx >= instrs ? it->instr_idx + 1 : instrs;
        }
    }

    uint64_t capacity = back_end_table_size(symbols_capacity, symbols);
    if (capacity > symbols_capacity) {
#define grow(table) table = back_end_grow_table(table, capacity, sizeof (*table))
        grow(back_end_sym_off);
        grow(back_end_sym_bytes);
        grow(back_end_sym_unsigned);
        grow(back_end_sym_elem);
        grow(back_end_sym_array_bytes);
        grow(back_end_slot_used);
        symbols_capacity = capacity;
    }

    capacity = back_end_table_size(instrs_capacity, instrs);
    if (capacity > instrs_capacity) {
        grow(back_end_instr_off);
        grow(back_end_live);
        grow(back_end_target);
        grow(back_end_short_br);
        grow(back_end_call_live);
        grow(back_end_flow_pos);
#undef grow
        instrs_capacity = capacity;
    }

    back_end_max_symbols = symbols;
    back_end_max_instrs  = instrs;
}

static void back_end_put_fn(struct ir_fn_decl *fn)
{
    back_end_reserve_tables(fn);

    uint64_t off       = back_end_seek();
    uint64_t jmps      = back_end_jmp_fixups.count;
    uint64_t calls     = back_end_call_fixups.count;
    uint64_t addrs     = back_end_addr_fixups.count;
    uint64_t maps      = back_end_map_entries.count;
    back_end_fn_name = fn->name;
    back_end_fn_body = fn->body;
    back_end_fn_ret_type = fn->ret_type;
    back_end_fn_ret_ptr_depth = fn->ptr_depth;
    back_end_fn_variadic = fn->variadic;
    back_end_va_named_stack = 0;
    {
        int argc  = 0;
        int fargc = 0;
        for (struct ir_node *it = fn->args; it; it = it->next) {
            struct ir_alloca *a = it->ir;
            if (data_type_is_float(a->dt) && a->ptr_depth == 0) {
                if (fargc++ >= back_end_max_float_call_args) {
                    back_end_va_named_stack += 8;
                }
                continue;
            }
            if (argc++ >= back_end_max_call_args) {
                back_end_va_named_stack += 8;
            }
        }
    }
    back_end_fn_regs = ir_reg_alloc_info(fn);
    back_end_analyze(fn);
    back_end_analyze_calls(fn);

    back_end_fn_last_stmt = back_end_last_stmt_of(fn);
    back_end_fn_has_call = 0;
    back_end_used_regs_mask = 0;
    back_end_used_fregs_mask = 0;
    memset(back_end_short_br, 0, back_end_max_instrs * sizeof (*back_end_short_br));
    memset(back_end_slot_used, 0, back_end_max_symbols * sizeof (*back_end_slot_used));
    back_end_trim_slots = 0;
    back_end_gen_pass(fn);
    back_end_trim_slots = 1;

    uint32_t discover  = back_end_used_regs_mask;
    uint32_t fdiscover = back_end_used_fregs_mask;
    back_end_seek_set(off);
    back_end_jmp_fixups.count = jmps;
    back_end_call_fixups.count = calls;
    back_end_addr_fixups.count = addrs;
    back_end_map_entries.count = maps;
    back_end_gen_pass(fn);

    back_end_relax();
    back_end_seek_set(off);
    back_end_jmp_fixups.count = jmps;
    back_end_call_fixups.count = calls;
    back_end_addr_fixups.count = addrs;
    back_end_map_entries.count = maps;
    hashmap_put(&back_end_mapping_fn, crc32_string(fn->name), off);
    back_end_emit_sym(fn->name, off);
    back_end_gen_pass(fn);

    if ((back_end_used_regs_mask & ~discover) || (back_end_used_fregs_mask & ~fdiscover)) {
        weak_fatal_error("`%s` writes a register the discovery pass missed", fn->name);
    }
    back_end_apply_jmp_fixups();
}


void back_end_set_relocatable(bool relocatable)
{
    back_end_relocatable = relocatable;
}

const struct back_end_reloc *back_end_relocs(uint64_t *count)
{
    *count = back_end_relocations.count;
    return back_end_relocations.data;
}

static void back_end_apply_call_fixups()
{
    uint64_t end = back_end_seek();

    vector_foreach(back_end_call_fixups, i) {
        struct back_end_call_fixup *f  = &vector_at(back_end_call_fixups, i);
        bool               ok = 0;
        uint64_t           to = hashmap_get(&back_end_mapping_fn, f->crc, &ok);

        back_end_seek_set(f->seek);

        if (back_end_relocatable) {
            /* Linker puts there the offset of function from
               the end of instruction: S + A - P, A = -4. Functions
               of the unit are called the same way: they may be in
               different sections, and weak function may be replaced
               by definition of other unit. */
            struct back_end_reloc r = {
                .off    = f->seek + back_end_call_rel_off,
                .addend = -4
            };
            strncpy(r.sym, f->name, sizeof (r.sym));
            vector_push_back(back_end_relocations, r);
            back_end_native_call(back_end_call_rel_off + 4);
            continue;
        }

        if (!ok) {
            weak_fatal_error("Cannot find `%s` function", f->name);
        }
        back_end_native_call((int) ((int64_t) to - (int64_t) f->seek));
    }

    back_end_seek_set(end);
    vector_clear(back_end_call_fixups);
}

static void back_end_put_le(uint64_t off, uint64_t value, int bytes)
{
    uint8_t buf[8];
    for (int i = 0; i < bytes; ++i)
        buf[i] = (uint8_t) (value >> (i * 8));
    back_end_seek_set(off);
    back_end_put(buf, bytes);
}

/* Self-contained program keeps objects with static storage
   right after the code, in the same loadable segment, so
   all addresses are known. */
static void back_end_put_data(struct ir_unit *unit)
{
    uint64_t  end  = back_end_seek();
    uint64_t *offs = calloc(unit->globals_count + 1, sizeof (uint64_t));

    for (uint64_t i = 0; i < unit->globals_count; ++i) {
        struct ir_global *g = &unit->globals[i];

        if (g->is_extern && back_end_is_va_object(g->name))
            continue;
        if (g->is_extern)
            weak_fatal_error("Undefined reference to `%s`", g->name);

        uint64_t align = g->align > 0 ? g->align : 1;
        end = (end + align - 1) / align * align;
        offs[i] = end;

        back_end_seek_set(end);
        for (uint64_t b = 0; b < g->size; ++b) {
            uint8_t byte = g->data ? g->data[b] : 0;
            back_end_put(&byte, 1);
        }
        end += g->size;
    }

    /* Offset of object or function. */
#define BACK_END_SYM_OFF(sym_, out_)                                         \
    do {                                                                     \
        bool found = 0;                                                      \
        for (uint64_t j = 0; j < unit->globals_count && !found; ++j)         \
            if (!strcmp(unit->globals[j].name, (sym_))) {                    \
                (out_) = offs[j];                                            \
                found = 1;                                                   \
            }                                                                \
        if (!found)                                                          \
            (out_) = hashmap_get(&back_end_mapping_fn, crc32_string(sym_), &found); \
        if (!found)                                                          \
            weak_fatal_error("Undefined reference to `%s`", (sym_));         \
    } while (0)

    for (uint64_t i = 0; i < unit->globals_count; ++i) {
        struct ir_global *g = &unit->globals[i];
        for (uint64_t r = 0; r < g->relocs_count; ++r) {
            uint64_t to = 0;
            BACK_END_SYM_OFF(g->relocs[r].sym, to);
            back_end_put_le(offs[i] + g->relocs[r].off, elf_text_vaddr() + to + g->relocs[r].addend, 8);
        }
    }

    vector_foreach(back_end_addr_fixups, i) {
        struct back_end_data_ref *f  = &vector_at(back_end_addr_fixups, i);
        uint64_t                    to = 0;
        BACK_END_SYM_OFF(f->sym, to);
        back_end_put_le(f->off, (uint64_t) (int64_t) (to - (f->off + 4)), 4);
    }

#undef BACK_END_SYM_OFF

    free(offs);
    back_end_seek_set(end);
}

void back_end_gen(struct ir_unit *unit)
{
    bool     ok       = 0;
    uint64_t main_off = 0;
    uint64_t end      = 0;

    hashmap_reset(&back_end_mapping_fn, 32);
    vector_clear(back_end_jmp_fixups);
    vector_clear(back_end_call_fixups);
    vector_clear(back_end_epi_fixups);
    vector_clear(back_end_map_entries);

    ir_reg_alloc(unit, back_end_var_regs, back_end_fvar_regs);
    // ir_dump_unit(stdout, unit);

    back_end_seek_set(0);
    vector_clear(back_end_relocations);
    vector_clear(back_end_addr_fixups);
    back_end_unit = unit;
    back_end_index_globals();

    if (!back_end_relocatable) {
        back_end_emit_sym("_start", 0);
        /* Reserve the stub, `main` is not laid out yet. */
        back_end_native_start(0);
    }

    for (struct ir_node *it = unit->fn_decls; it; it = it->next) {
        back_end_put_fn(it->ir);
    }

    back_end_apply_call_fixups();

    if (back_end_relocatable) {
        back_end_fn_regs = NULL;
        ir_reg_alloc_reset();
        return;
    }

    main_off = hashmap_get(&back_end_mapping_fn, crc32_string("main"), &ok);
    if (!ok) {
        weak_fatal_error("No `main` function");
    }

    back_end_put_data(unit);

    end = back_end_seek();
    back_end_seek_set(0);
    back_end_native_start(main_off);
    back_end_seek_set(end);

    back_end_fn_regs = NULL;
    ir_reg_alloc_reset();
}
