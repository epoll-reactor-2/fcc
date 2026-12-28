/* risc_v.h - RISC-V backend.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_RISC_V_H
#define WEAK_COMPILER_BACKEND_RISC_V_H

#include "back_end/back_end.h"
#include "util/compiler.h"
#include "util/diagnostic.h"
#include "util/mem.h"
#include <asm-generic/unistd.h>
#include <stdbool.h>
#include <stdint.h>

/**********************************************
 **           Instruction codes              **
 **********************************************/

/* R type */
#define risc_v_R_add                (0b0110011 + (0 << 12)     )
#define risc_v_R_sub                (0b0110011 + (0 << 12) + (0b0100000 << 25))
#define risc_v_R_xor                (0b0110011 + (4 << 12)     )
#define risc_v_R_or                 (0b0110011 + (6 << 12)     )
#define risc_v_R_and                (0b0110011 + (7 << 12)     )
#define risc_v_R_sll                (0b0110011 + (1 << 12)     )
#define risc_v_R_srl                (0b0110011 + (5 << 12)     )
#define risc_v_R_sra                (0b0110011 + (5 << 12) + (0b0100000 << 25))
#define risc_v_R_slt                (0b0110011 + (2 << 12)     )
#define risc_v_R_sltu               (0b0110011 + (3 << 12)     )
/* I type */
#define risc_v_I_addi               (0b0010011                 )
#define risc_v_I_slli               (0b0010011 + (1 << 12)     )
#define risc_v_I_slti               (0b0010011 + (2 << 12)     )
#define risc_v_I_xori               (0b0010011 + (4 << 12)     )
#define risc_v_I_sltiu              (0b0010011 + (3 << 12)     )
#define risc_v_I_ori                (0b0010011 + (6 << 12)     )
#define risc_v_I_andi               (0b0010011 + (7 << 12)     )
#define risc_v_I_srli               (0b0010011 + (5 << 12)     )
#define risc_v_I_srai               (0b0010011 + (5 << 12) + (0b0100000 << 25))

#define risc_v_I_addiw              (0b0011011)
#define risc_v_I_slliw              (0b0011011 + (1 << 12)     )
#define risc_v_I_srliw              (0b0011011 + (5 << 12)     )
#define risc_v_I_sraiw              (0b0011011 + (5 << 12) + (0b0100000 << 25))
/* Load/store */
#define risc_v_I_lb                 (0b0000011                 )
#define risc_v_I_lh                 (0b0000011 + (1 << 12)     )
#define risc_v_I_lw                 (0b0000011 + (2 << 12)     )
#define risc_v_I_ld                 (0b0000011 + (3 << 12)     )
#define risc_v_I_lbu                (0b0000011 + (4 << 12)     )
#define risc_v_I_lhu                (0b0000011 + (5 << 12)     )
#define risc_v_I_lwu                (0b0000011 + (6 << 12)     )
#define risc_v_S_sb                 (0b0100011                 )
#define risc_v_S_sh                 (0b0100011 + (1 << 12)     )
#define risc_v_S_sw                 (0b0100011 + (2 << 12)     )
#define risc_v_S_sd                 (0b0100011 + (3 << 12)     )
/* Branches */
#define risc_v_B_beq                (0b1100011                 )
#define risc_v_B_bne                (0b1100011 + (1 << 12)     )
#define risc_v_B_blt                (0b1100011 + (4 << 12)     )
#define risc_v_B_bge                (0b1100011 + (5 << 12)     )
#define risc_v_B_bltu               (0b1100011 + (6 << 12)     )
#define risc_v_B_bgeu               (0b1100011 + (7 << 12)     )
/* Jumps */
#define risc_v_I_jal                (0b1101111                 )
#define risc_v_I_jalr               (0b1100111                 )
/* Misc */
#define risc_v_I_lui                (0b0110111                 )
#define risc_v_I_auipc              (0b0010111                 )
#define risc_v_I_ecall              (0b1110011                 )
#define risc_v_I_ebreak             (0b1110011 + (1 << 20)     )
/* M */
#define risc_v_M_mul                (0b0110011 + (1 << 25)     )
#define risc_v_M_div                (0b0110011 + (1 << 25) + (4 << 12))
#define risc_v_M_mod                (0b0110011 + (1 << 25) + (6 << 12))
#define risc_v_M_divu               (0b0110011 + (1 << 25) + (5 << 12))
#define risc_v_M_modu               (0b0110011 + (1 << 25) + (7 << 12))

#define risc_v_F_flw                (0b0000111 + (2 << 12))
#define risc_v_F_fsw                (0b0100111 + (2 << 12))
#define risc_v_F_fadd_s             (0b1010011 + (0x00U << 25))
#define risc_v_F_fsub_s             (0b1010011 + (0x04U << 25))
#define risc_v_F_fmul_s             (0b1010011 + (0x08U << 25))
#define risc_v_F_fdiv_s             (0b1010011 + (0x0CU << 25))
#define risc_v_F_fsgnj_s            (0b1010011 + (0x10U << 25) + (0 << 12))
#define risc_v_F_fle_s              (0b1010011 + (0x50U << 25) + (0 << 12))
#define risc_v_F_flt_s              (0b1010011 + (0x50U << 25) + (1 << 12))
#define risc_v_F_feq_s              (0b1010011 + (0x50U << 25) + (2 << 12))
#define risc_v_F_fcvt_w_s           (0b1010011 + (0x60U << 25) + (1 << 12))
#define risc_v_F_fcvt_s_w           (0b1010011 + (0x68U << 25) + (0 << 12))
#define risc_v_F_fcvt_d_s           (0b1010011 + (0x21U << 25) + (0 << 12))
#define risc_v_F_fmv_x_w            (0b1010011 + (0x70U << 25) + (0 << 12))
#define risc_v_F_fmv_w_x            (0b1010011 + (0x78U << 25) + (0 << 12))
/* D. Conversions to integer round toward zero, rs2 selects
   integer type: 2 is signed 64-bit, 3 is unsigned 64-bit. */
#define risc_v_D_fld                (0b0000111 + (3 << 12))
#define risc_v_D_fsd                (0b0100111 + (3 << 12))
#define risc_v_D_fadd_d             (0b1010011 + (0x01U << 25))
#define risc_v_D_fsub_d             (0b1010011 + (0x05U << 25))
#define risc_v_D_fmul_d             (0b1010011 + (0x09U << 25))
#define risc_v_D_fdiv_d             (0b1010011 + (0x0DU << 25))
#define risc_v_D_fsgnj_d            (0b1010011 + (0x11U << 25) + (0 << 12))
#define risc_v_D_fle_d              (0b1010011 + (0x51U << 25) + (0 << 12))
#define risc_v_D_flt_d              (0b1010011 + (0x51U << 25) + (1 << 12))
#define risc_v_D_feq_d              (0b1010011 + (0x51U << 25) + (2 << 12))
#define risc_v_D_fcvt_l_d           (0b1010011 + (0x61U << 25) + (1 << 12))
#define risc_v_D_fcvt_d_l           (0b1010011 + (0x69U << 25) + (0 << 12))
#define risc_v_D_fcvt_s_d           (0b1010011 + (0x20U << 25) + (0 << 12))
#define risc_v_D_fmv_d_x            (0b1010011 + (0x79U << 25) + (0 << 12))

/* Integral registers */
#define risc_v_reg_zero              0
#define risc_v_reg_ra                1
#define risc_v_reg_sp                2
#define risc_v_reg_gp                3
#define risc_v_reg_tp                4
#define risc_v_reg_t0                5
#define risc_v_reg_t1                6
#define risc_v_reg_t2                7
#define risc_v_reg_s0                8
#define risc_v_reg_s1                9
#define risc_v_reg_a0               10
#define risc_v_reg_a1               11
#define risc_v_reg_a2               12
#define risc_v_reg_a3               13
#define risc_v_reg_a4               14
#define risc_v_reg_a5               15
#define risc_v_reg_a6               16
#define risc_v_reg_a7               17
#define risc_v_reg_s2               18
#define risc_v_reg_s3               19
#define risc_v_reg_s4               20
#define risc_v_reg_s5               21
#define risc_v_reg_s6               22
#define risc_v_reg_s7               23
#define risc_v_reg_s8               24
#define risc_v_reg_s9               25
#define risc_v_reg_s10              26
#define risc_v_reg_s11              27
#define risc_v_reg_t3               28
#define risc_v_reg_t4               29
#define risc_v_reg_t5               30
#define risc_v_reg_t6               31

/* Floating point registers */
#define risc_v_reg_ft0               0
#define risc_v_reg_ft1               1
#define risc_v_reg_ft2               2
#define risc_v_reg_ft3               3
#define risc_v_reg_ft4               4
#define risc_v_reg_ft5               5
#define risc_v_reg_ft6               6
#define risc_v_reg_ft7               7
#define risc_v_reg_fs0               8
#define risc_v_reg_fs1               9
#define risc_v_reg_fa0              10
#define risc_v_reg_fa1              11
#define risc_v_reg_fa2              12
#define risc_v_reg_fa3              13
#define risc_v_reg_fa4              14
#define risc_v_reg_fa5              15
#define risc_v_reg_fa6              16
#define risc_v_reg_fa7              17
#define risc_v_reg_fs2              18
#define risc_v_reg_fs3              19
#define risc_v_reg_fs4              20
#define risc_v_reg_fs5              21
#define risc_v_reg_fs6              22
#define risc_v_reg_fs7              23
#define risc_v_reg_fs8              24
#define risc_v_reg_fs9              25
#define risc_v_reg_fs10             26
#define risc_v_reg_fs11             27
#define risc_v_reg_ft8              28
#define risc_v_reg_ft9              29
#define risc_v_reg_ft10             30
#define risc_v_reg_ft11             31

/**********************************************
 **            ISA-agnostic API              **
 **********************************************/

/* Everything named `back_end_*` below implements the contract
   stated in back_end/native.h. Everything named `risc_v_*` is
   private to this file. */

static const int back_end_reg_pool[] = {
    risc_v_reg_s1,  risc_v_reg_s2,  risc_v_reg_s3,
    risc_v_reg_s4,  risc_v_reg_s5,  risc_v_reg_s6,
    risc_v_reg_s7,  risc_v_reg_s8,  risc_v_reg_s9,
    risc_v_reg_s10, risc_v_reg_s11
};
static const int back_end_freg_pool[] = {
    risc_v_reg_fs1,  risc_v_reg_fs2,  risc_v_reg_fs3,
    risc_v_reg_fs4,  risc_v_reg_fs5,  risc_v_reg_fs6,
    risc_v_reg_fs7,  risc_v_reg_fs8,  risc_v_reg_fs9,
    risc_v_reg_fs10, risc_v_reg_fs11
};

#define back_end_reg_pool_size          __weak_array_size(back_end_reg_pool)
#define back_end_freg_pool_size         __weak_array_size(back_end_freg_pool)

/* Both pools are made of `s*` / `fs*` registers, which a callee
   has to preserve. */
#define back_end_reg_pool_callee_saved  1
#define back_end_freg_pool_callee_saved 1

/* Scratch integer register of the code generator. Nothing in
   this file writes it unless it is passed as a destination. */
#define back_end_reg_scratch            risc_v_reg_t0
#define back_end_reg_sp                 risc_v_reg_sp

/* Byte order of the target, used to pack constant data
   (like string literals) into words. */
#define back_end_little_endian          1

/* Size of a stack slot preserving one pool register. */
#define back_end_reg_save_bytes         8
#define back_end_freg_save_bytes        8

#define back_end_max_call_args          8
/** Offset of stack arguments from stack pointer at entry. */
#define back_end_incoming_args_off      0
/* Relocatable code is not supported for RISC-V, calls are
   resolved inside of program only. */
#define back_end_call_rel_off           0
#define back_end_max_float_call_args    8
#define back_end_max_symbols            65536
#define back_end_max_instrs             65536

/* Materializing an immediate which does not fit the instruction
   needs a register. `t1` and `t2` are private to this file: they
   are neither in a pool, nor a part of the calling convention,
   nor `back_end_reg_scratch` (which belongs to the code
   generator and may hold a live value), so they are free to be
   taken for the duration of a single `back_end_native_*` call.

   One of them may already be an operand of the very instruction
   being encoded, hence the fallback. */
#define risc_v_reg_tmp              risc_v_reg_t1
#define risc_v_reg_tmp_alt          risc_v_reg_t2

#define back_end_branch_min_off     (-4096)
#define back_end_branch_max_off     ( 4094)

static inline int risc_v_scratch_reg(int rds, int r)
{
    if (r == risc_v_reg_tmp || rds == risc_v_reg_tmp) {
        return risc_v_reg_tmp_alt;
    }
    return risc_v_reg_tmp;
}

/**********************************************
 **            RISC-V encoding               **
 **********************************************/

static bool risc_v_is_valid_imm(int32_t imm)
{
    return (((int32_t) (((uint32_t) imm) << 20)) >> 20) == imm;
}

static inline void risc_v_20_imm_op(uint32_t op, int32_t reg, int32_t imm)
{
    uint8_t code[4] = {0};
    write_uint32_le_m(code, op | (reg << 7) | (imm & 0xFFFFF000));
    back_end_put(code, 4);
}

static inline void risc_v_jal(int reg, int off)
{
    union {
        uint8_t  code[4];
        uint32_t instr;
    } u;

    u.instr = risc_v_I_jal
            | ( (uint32_t) reg <<  7)
            | (((uint32_t)(off >>  1) & 0x3FF) << 21)
            | (((uint32_t)(off >> 11) & 0x1  ) << 20)
            | (((uint32_t)(off >> 12) & 0xFF ) << 12)
            | (((uint32_t)(off >> 20) & 0x1  ) << 31);
    back_end_put(u.code, 4);
}

static void risc_v_b_op(uint32_t op, int rs1, int rs2, int off)
{
    uint32_t imm = (uint32_t) off;
    uint8_t  code[4] = {0};

    write_uint32_le_m(
        code,
          op
        | (((imm >>   11)  & 0x1 ) <<  7)
        | (((imm >>    1)  & 0xF ) <<  8)
        | (( rs1  & 0x1F) << 15  )
        | (( rs2  & 0x1F) << 20  )
        | (((imm >>    5)  & 0x3F) << 25)
        | (((imm >>   12)  & 0x1 ) << 31)
    );
    back_end_put(code, 4);
}

/* Load [31:12] bits of the register from 20-bit imm, signextend & zero lower bits */
static void risc_v_lui(int32_t reg, int32_t imm)
{
    risc_v_20_imm_op(0x37, reg, imm);
}

/* Load PC + [31:12] imm to register */
static inline void risc_v_auipc(int32_t reg, int32_t imm)
{
    risc_v_20_imm_op(0x17, reg, imm);
}

static inline void risc_v_r_op(int op, int rds, int r1, int r2)
{
    uint8_t code[4] = {0};
    write_uint32_le_m(code, op | (rds << 7) | (r1 << 15) | (r2 << 20));
    back_end_put(code, 4);
}

/* I-type operation (sign-extended 12-bit immediate) */
static inline void risc_v_i_op_internal(int op, int rds, int r, uint32_t imm)
{
    uint8_t code[4];
    write_uint32_le_m(code, op | (rds << 7) | (r << 15) | (imm << 20));
    back_end_put(code, 4);
}

static inline void risc_v_s_op_internal(int op, int reg, int addr, int off)
{
    uint8_t code[4];
    write_uint32_le_m(
        code, op
            | ((off  & 0x1F)    <<  7)
            | ( addr            << 15)
            | ( reg             << 20)
            | ( ((uint32_t) off >>  5) << 25)
    );
    back_end_put(code, 4);
}

static inline void risc_v_native_setreg32s(int reg, int imm);

static inline void risc_v_s_op(int op, int reg, int addr, int off)
{
    if (risc_v_is_valid_imm(off)) {
        risc_v_s_op_internal(op, reg, addr, off);
        return;
    }

    /* Form the address in a scratch register and store at
       offset 0 of it. */
    int rtmp = risc_v_scratch_reg(reg, addr);
    risc_v_native_setreg32s(rtmp, off);
    risc_v_r_op(risc_v_R_add, rtmp, rtmp, addr);
    risc_v_s_op_internal(op, reg, rtmp, 0);
}

/* Set native register reg to sign-extended 32-bit imm */
static inline void risc_v_native_setreg32s(int reg, int imm)
{
    if (!risc_v_is_valid_imm(imm)) {
        /* Upper 20 bits aren't sign-extension. */
        if (imm & 0x800) {
            /* Lower 12-bit part will sign-extend and subtract 0x1000 from LUI value. */
            imm += 0x1000;
        }
        risc_v_lui(reg, imm);
        if ((imm & 0xFFF) != 0) {
            risc_v_i_op_internal(risc_v_I_addi, reg, reg, imm & 0xFFF);
        }
    } else {
        risc_v_i_op_internal(risc_v_I_addi, reg, risc_v_reg_zero, imm & 0xFFF);
    }
}

static inline void risc_v_native_setreg32(int reg, int imm)
{
    risc_v_native_setreg32s(reg, imm);
}

static inline int risc_v_i_to_r(int op)
{
    return op | 0x20;
}

static inline int risc_v_is_load_op(int op)
{
    return (op & 0xFF) == 0x03;
}

static inline int risc_v_sign_extend(uint64_t val, uint8_t bits)
{
    return ((int)(val << (64 - bits))) >> (64 - bits);
}

static inline void risc_v_i_op(int op, int rds, int r, int32_t imm)
{
    if (risc_v_is_valid_imm(imm)) {
        risc_v_i_op_internal(op, rds, r, imm);
    } else if (!risc_v_is_load_op(op)) {
        if ((op == risc_v_I_addi || op == risc_v_I_addiw) && risc_v_is_valid_imm(imm >> 1)) {
            risc_v_i_op_internal(op, rds, r, imm >> 1);
            risc_v_i_op_internal(op, rds, rds, imm - (imm >> 1));
        } else {
            int rtmp = risc_v_scratch_reg(rds, r);
            risc_v_native_setreg32(rtmp, imm);
            risc_v_r_op(risc_v_i_to_r(op), rds, r, rtmp);
        }
    } else {
        int imm_lo = risc_v_sign_extend(imm, 12);
        int rtmp   = risc_v_scratch_reg(rds, r);
        risc_v_lui(rtmp, imm - imm_lo);
        risc_v_r_op(risc_v_R_add, rtmp, rtmp, r);
        risc_v_i_op_internal(op, rds, rtmp, imm_lo);
    }
}

/**********************************************
 **        Floating point encoding           **
 **********************************************/

static inline void risc_v_fp_r_op(uint32_t op, int dst, int src1, int src2)
{
    uint8_t code[4] = {0};

    write_uint32_le_m(
        code,
          op
        | (((uint32_t) dst  & 0x1F) <<  7)
        | (((uint32_t) src1 & 0x1F) << 15)
        | (((uint32_t) src2 & 0x1F) << 20)
    );
    back_end_put(code, 4);
}

/**********************************************
 **         Generic instructions             **
 **********************************************/

static inline int back_end_return_reg()
{
    return risc_v_reg_a0;
}

static inline int back_end_arg_reg(int idx)
{
    return risc_v_reg_a0 + idx;
}

static inline void back_end_native_add(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_add, dst, src1, src2);
}

static inline void back_end_native_addi(int dst, int src1, int imm)
{
    risc_v_i_op(risc_v_I_addi, dst, src1, imm);
}

static inline void back_end_native_addiw(int dst, int src1, int imm)
{
    risc_v_i_op(risc_v_I_addiw, dst, src1, imm);
}

static inline void back_end_native_sub(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sub, dst, src1, src2);
}

static inline void back_end_native_div(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_M_div, dst, src1, src2);
}

static inline void back_end_native_mul(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_M_mul, dst, src1, src2);
}

static inline void back_end_native_xor(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_xor, dst, src1, src2);
}

static inline void back_end_native_and(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_and, dst, src1, src2);
}

static inline void back_end_native_or(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_or, dst, src1, src2);
}

static inline void back_end_native_sra(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sra, dst, src1, src2);
}

static inline void back_end_native_srl(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_srl, dst, src1, src2);
}

static inline void back_end_native_xori(int dst, int src1, int imm)
{
    risc_v_i_op(risc_v_I_xori, dst, src1, imm);
}

static inline void back_end_native_sll(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sll, dst, src1, src2);
}

static inline void back_end_native_mod(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_M_mod, dst, src1, src2);
}

static inline void back_end_native_divu(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_M_divu, dst, src1, src2);
}

static inline void back_end_native_modu(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_M_modu, dst, src1, src2);
}

static inline void back_end_native_sgtu(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sltu, dst, src2, src1);
}

static inline void back_end_native_sleu(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sltu, dst, src2, src1);
    risc_v_i_op_internal(risc_v_I_xori, dst, dst, 1);
}

static inline void back_end_native_sgeu(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sltu, dst, src1, src2);
    risc_v_i_op_internal(risc_v_I_xori, dst, dst, 1);
}

static inline void back_end_native_slt(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_slt, dst, src1, src2);
}

static inline void back_end_native_sltu(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sltu, dst, src1, src2);
}

static inline void back_end_native_slti(int dst, int src1, int imm)
{
    risc_v_i_op(risc_v_I_slti, dst, src1, imm);
}

static inline void back_end_native_sltiu(int dst, int src1, int imm)
{
    risc_v_i_op(risc_v_I_sltiu, dst, src1, imm);
}

static inline void back_end_native_andi(int dst, int src1, int imm)
{
    risc_v_i_op(risc_v_I_andi, dst, src1, imm);
}

static inline void back_end_native_slli(int dst, int src1, int imm)
{
    risc_v_i_op(risc_v_I_slli, dst, src1, imm);
}

static inline void back_end_native_ori(int dst, int src1, int imm)
{
    risc_v_i_op(risc_v_I_ori, dst, src1, imm);
}

static inline void back_end_native_mv(int dst, int src1)
{
    risc_v_i_op_internal(risc_v_I_addi, dst, src1, 0);
}

static inline void back_end_native_snez(int dst, int src1)
{
    risc_v_r_op(risc_v_R_sltu, dst, risc_v_reg_zero, src1);
}

static inline void back_end_native_seqz(int dst, int src1)
{
    risc_v_i_op(risc_v_I_sltiu, dst, src1, 1);
}

/* Comparisons, `dst` is 1 when the relation holds and 0
   otherwise. */
static inline void back_end_native_sgt(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_slt, dst, src2, src1);
}

static inline void back_end_native_sle(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_slt, dst, src2, src1);
    risc_v_i_op_internal(risc_v_I_xori, dst, dst, 1);
}

static inline void back_end_native_sge(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_slt, dst, src1, src2);
    risc_v_i_op_internal(risc_v_I_xori, dst, dst, 1);
}

static inline void back_end_native_seq(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sub, dst, src1, src2);
    back_end_native_seqz(dst, dst);
}

static inline void back_end_native_sne(int dst, int src1, int src2)
{
    risc_v_r_op(risc_v_R_sub, dst, src1, src2);
    back_end_native_snez(dst, dst);
}

static inline void back_end_native_sext_w(int dst, int src1)
{
    risc_v_i_op_internal(risc_v_I_addiw, dst, src1, 0);
}

/* Sign-extend the lowest byte, like a load of a `char` would. */
static inline void back_end_native_sext_b(int dst, int src1)
{
    risc_v_i_op_internal(risc_v_I_slli, dst, src1, 56);
    risc_v_i_op_internal(risc_v_I_srai, dst, dst, 56);
}

static inline void back_end_native_sext_h(int dst, int src1)
{
    risc_v_i_op_internal(risc_v_I_slli, dst, src1, 48);
    risc_v_i_op_internal(risc_v_I_srai, dst, dst, 48);
}

static inline void back_end_native_zext_w(int dst, int src1)
{
    risc_v_i_op_internal(risc_v_I_slli, dst, src1, 32);
    risc_v_i_op_internal(risc_v_I_srli, dst, dst, 32);
}

static inline void back_end_native_zext_h(int dst, int src1)
{
    risc_v_i_op_internal(risc_v_I_slli, dst, src1, 48);
    risc_v_i_op_internal(risc_v_I_srli, dst, dst, 48);
}

static inline void back_end_native_zext_b(int dst, int src1)
{
    risc_v_i_op_internal(risc_v_I_andi, dst, src1, 0xFF);
}

#define risc_v_instr_size           4

static inline int back_end_jmp_size()
{
    return risc_v_instr_size;
}

static inline int back_end_branch_size()
{
    return risc_v_instr_size;
}

/* An inverted branch over an unconditional jump. */
static inline int back_end_branch_far_size()
{
    return 2 * risc_v_instr_size;
}

static inline void back_end_native_li(int dst, int imm)
{
    risc_v_native_setreg32s(dst, imm);
}

/* Upper 32 bits are built in dst, the lower ones are added
   in 11 + 11 + 10 bits portions, so `addi` immediate is
   never negative. */
static inline void back_end_native_lea_pcrel(unused int dst)
{
    weak_fatal_error("Objects with static storage are not supported for RISC-V");
}

static inline void back_end_native_ld_pcrel(unused int dst)
{
    weak_fatal_error("Objects with static storage are not supported for RISC-V");
}

static inline void back_end_native_add_tp(unused int dst)
{
    weak_fatal_error("Thread-local objects are not supported for RISC-V");
}

static inline void back_end_native_li64(int dst, int64_t imm)
{
    if (imm >= INT32_MIN && imm <= INT32_MAX) {
        risc_v_native_setreg32s(dst, (int32_t) imm);
        return;
    }

    uint64_t u = (uint64_t) imm;

    risc_v_native_setreg32s(dst, (int32_t) (u >> 32));
    risc_v_i_op_internal(risc_v_I_slli, dst, dst, 11);
    risc_v_i_op_internal(risc_v_I_ori,  dst, dst, (u >> 21) & 0x7FF);
    risc_v_i_op_internal(risc_v_I_slli, dst, dst, 11);
    risc_v_i_op_internal(risc_v_I_ori,  dst, dst, (u >> 10) & 0x7FF);
    risc_v_i_op_internal(risc_v_I_slli, dst, dst, 10);
    risc_v_i_op_internal(risc_v_I_ori,  dst, dst, u & 0x3FF);
}

static inline int back_end_float_return_reg()
{
    return risc_v_reg_fa0;
}

static inline int back_end_float_arg_reg(int idx)
{
    return risc_v_reg_fa0 + idx;
}

/* Floating point values in registers are binary64, `float`
   is converted on loads and stores. Single precision load and
   store do not convert the value. */
static inline void back_end_native_flw(int fdst, int addr, int off)
{
    risc_v_i_op(risc_v_F_flw, fdst, addr, off);
}

static inline void back_end_native_fsw(int fsrc, int addr, int off)
{
    risc_v_s_op(risc_v_F_fsw, fsrc, addr, off);
}

static inline void back_end_native_fld(int fdst, int addr, int off)
{
    risc_v_i_op(risc_v_D_fld, fdst, addr, off);
}

static inline void back_end_native_fsd(int fsrc, int addr, int off)
{
    risc_v_s_op(risc_v_D_fsd, fsrc, addr, off);
}

static inline void back_end_native_fadd(int fdst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_fadd_d, fdst, fsrc1, fsrc2);
}

static inline void back_end_native_fsub(int fdst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_fsub_d, fdst, fsrc1, fsrc2);
}

static inline void back_end_native_fmul(int fdst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_fmul_d, fdst, fsrc1, fsrc2);
}

static inline void back_end_native_fdiv(int fdst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_fdiv_d, fdst, fsrc1, fsrc2);
}

static inline void back_end_native_feq(int dst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_feq_d, dst, fsrc1, fsrc2);
}

static inline void back_end_native_flt(int dst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_flt_d, dst, fsrc1, fsrc2);
}

static inline void back_end_native_fle(int dst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_fle_d, dst, fsrc1, fsrc2);
}

static inline void back_end_native_fgt(int dst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_flt_d, dst, fsrc2, fsrc1);
}

static inline void back_end_native_fge(int dst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_fle_d, dst, fsrc2, fsrc1);
}

static inline void back_end_native_fne(int dst, int fsrc1, int fsrc2)
{
    risc_v_fp_r_op(risc_v_D_feq_d, dst, fsrc1, fsrc2);
    risc_v_i_op_internal(risc_v_I_xori, dst, dst, 1);
}

static inline void back_end_native_fmv_w_x(int fdst, int src)
{
    risc_v_fp_r_op(risc_v_F_fmv_w_x, fdst, src, 0);
}

static inline void back_end_native_fmv_d_x(int fdst, int src)
{
    risc_v_fp_r_op(risc_v_D_fmv_d_x, fdst, src, 0);
}

static inline void back_end_native_fmv_x_w(int dst, int fsrc)
{
    risc_v_fp_r_op(risc_v_F_fmv_x_w, dst, fsrc, 0);
}

static inline void back_end_native_fmv(int fdst, int fsrc)
{
    risc_v_fp_r_op(risc_v_D_fsgnj_d, fdst, fsrc, fsrc);
}

/* Binary64 constant given by its bits. */
static inline void back_end_native_fli(int fdst, int64_t bits)
{
    if (!bits) {
        risc_v_fp_r_op(risc_v_D_fmv_d_x, fdst, risc_v_reg_zero, 0);
        return;
    }
    back_end_native_li64(risc_v_reg_tmp, bits);
    risc_v_fp_r_op(risc_v_D_fmv_d_x, fdst, risc_v_reg_tmp, 0);
}

static inline void back_end_native_fzero(int fdst)
{
    risc_v_fp_r_op(risc_v_D_fmv_d_x, fdst, risc_v_reg_zero, 0);
}

/* Signed 64-bit integer to double. */
static inline void back_end_native_fcvt_d_l(int fdst, int src)
{
    risc_v_fp_r_op(risc_v_D_fcvt_d_l, fdst, src, 2);
}

/* Unsigned 64-bit integer to double. */
static inline void back_end_native_fcvt_d_lu(int fdst, int src, unused int ftmp)
{
    risc_v_fp_r_op(risc_v_D_fcvt_d_l, fdst, src, 3);
}

/* Single precision to double precision. */
static inline void back_end_native_fcvt_d_s(int fdst, int src)
{
    risc_v_fp_r_op(risc_v_F_fcvt_d_s, fdst, src, 0);
}

/* Double precision to single precision. */
static inline void back_end_native_fcvt_s_d(int fdst, int src)
{
    risc_v_fp_r_op(risc_v_D_fcvt_s_d, fdst, src, 1);
}

/* Number of floating point argument registers is not passed. */
static inline void back_end_native_vararg_fregs(unused int count)
{
}

/* Double to signed 64-bit integer, rounded toward zero. */
static inline void back_end_native_fcvt_l_d(int dst, int freg)
{
    risc_v_fp_r_op(risc_v_D_fcvt_l_d, dst, freg, 2);
}

/* Double to unsigned 64-bit integer, rounded toward zero. */
static inline void back_end_native_fcvt_lu_d(int dst, int freg, unused int ftmp)
{
    risc_v_fp_r_op(risc_v_D_fcvt_l_d, dst, freg, 3);
}

static inline void back_end_native_lb(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lb, dst, addr, off);
}

static inline void back_end_native_lbu(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lbu, dst, addr, off);
}

static inline void back_end_native_lh(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lh, dst, addr, off);
}

static inline void back_end_native_lhu(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lhu, dst, addr, off);
}

static inline void back_end_native_lw(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lw, dst, addr, off);
}

static inline void back_end_native_lwu(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lwu, dst, addr, off);
}

static inline void back_end_native_ld(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_ld, dst, addr, off);
}

static inline void back_end_native_sb(int dst, int addr, int off)
{
    risc_v_s_op(risc_v_S_sb, dst, addr, off);
}

static inline void back_end_native_sh(int dst, int addr, int off)
{
    risc_v_s_op(risc_v_S_sh, dst, addr, off);
}

static inline void back_end_native_sw(int dst, int addr, int off)
{
    risc_v_s_op(risc_v_S_sw, dst, addr, off);
}

static inline void back_end_native_sd(int dst, int addr, int off)
{
    risc_v_s_op(risc_v_S_sd, dst, addr, off);
}

/* Store of a constant of `bytes` (1, 2, 4 or 8) size. */
static inline void back_end_native_store_imm(int imm, int addr, int off, int bytes)
{
    int src = risc_v_reg_zero;

    if (imm != 0) {
        src = risc_v_scratch_reg(addr, addr);
        back_end_native_li(src, imm);
    }

    switch (bytes) {
    case 1:  back_end_native_sb(src, addr, off); break;
    case 2:  back_end_native_sh(src, addr, off); break;
    case 4:  back_end_native_sw(src, addr, off); break;
    default: back_end_native_sd(src, addr, off); break;
    }
}

static inline void back_end_native_ret()
{
    risc_v_i_op(risc_v_I_jalr, risc_v_reg_zero, risc_v_reg_ra, 0);
}

static inline void back_end_native_call(int off)
{
    risc_v_jal(risc_v_reg_ra, off);
}

static inline void back_end_native_call_reg(int reg)
{
    risc_v_i_op(risc_v_I_jalr, risc_v_reg_ra, reg, 0);
}

static inline void back_end_native_jmp(int off)
{
    risc_v_jal(risc_v_reg_zero, off);
}

static inline void back_end_native_beq(int src1, int src2, int off)
{
    risc_v_b_op(risc_v_B_beq, src1, src2, off);
}

static inline void back_end_native_bne(int src1, int src2, int off)
{
    risc_v_b_op(risc_v_B_bne, src1, src2, off);
}

static inline void back_end_native_beqz(int reg, int off)
{
    risc_v_b_op(risc_v_B_beq, reg, risc_v_reg_zero, off);
}

static inline void back_end_native_bnez(int reg, int off)
{
    risc_v_b_op(risc_v_B_bne, reg, risc_v_reg_zero, off);
}

/* Branches of any distance. `off` is relative to the start of
   the whole sequence, the jump is one instruction further. */
static inline void back_end_native_beqz_far(int reg, int off)
{
    risc_v_b_op(risc_v_B_bne, reg, risc_v_reg_zero, back_end_branch_far_size());
    risc_v_jal(risc_v_reg_zero, off - risc_v_instr_size);
}

static inline void back_end_native_bnez_far(int reg, int off)
{
    risc_v_b_op(risc_v_B_beq, reg, risc_v_reg_zero, back_end_branch_far_size());
    risc_v_jal(risc_v_reg_zero, off - risc_v_instr_size);
}

static inline bool back_end_native_imm_fits(int imm)
{
    return risc_v_is_valid_imm(imm);
}

static inline void back_end_native_ecall()
{
    uint8_t code[4] = {0};
    write_uint32_le_m(code, risc_v_I_ecall);
    back_end_put(code, 4);
}

static inline void back_end_native_jmp_reg(int reg)
{
    risc_v_i_op(risc_v_I_jalr, risc_v_reg_zero, reg, 0);
}

static inline void back_end_native_syscall_0(int syscall)
{
    back_end_native_li(risc_v_reg_a7, syscall);

    uint8_t code[4] = { risc_v_I_ecall, 0x00, 0x00, 0x00 };
    back_end_put(code, 4);
}

static inline void back_end_native_syscall_1(int syscall, int _1)
{
    back_end_native_li(risc_v_reg_a0, _1);
    back_end_native_syscall_0(syscall);
}

static inline void back_end_native_syscall_2(int syscall, int _1, int _2)
{
    back_end_native_li(risc_v_reg_a1, _2);
    back_end_native_syscall_1(syscall, _1);
}

static inline void back_end_native_syscall_3(int syscall, int _1, int _2, int _3)
{
    back_end_native_li(risc_v_reg_a2, _3);
    back_end_native_syscall_2(syscall, _1, _2);
}

static inline void back_end_native_syscall_4(int syscall, int _1, int _2, int _3, int _4)
{
    back_end_native_li(risc_v_reg_a3, _4);
    back_end_native_syscall_3(syscall, _1, _2, _3);
}

static inline void back_end_native_syscall_5(int syscall, int _1, int _2, int _3, int _4, int _5)
{
    back_end_native_li(risc_v_reg_a4, _5);
    back_end_native_syscall_4(syscall, _1, _2, _3, _4);
}

static inline void back_end_native_syscall_6(int syscall, int _1, int _2, int _3, int _4, int _5, int _6)
{
    back_end_native_li(risc_v_reg_a5, _6);
    back_end_native_syscall_5(syscall, _1, _2, _3, _4, _5);
}

static inline int back_end_align_to_16_bytes(int num)
{
    return (num + 15) & ~15;
}

/* A call overwrites `ra`, so a function making calls keeps it
   in the topmost slot of the frame. */
static inline int back_end_native_frame_size(int usage, bool has_call)
{
    return back_end_align_to_16_bytes(usage + (has_call ? 8 : 0));
}

static inline void back_end_native_prologue(int frame, bool has_call)
{
    if (frame) {
        back_end_native_addi(risc_v_reg_sp, risc_v_reg_sp, -frame);
    }
    if (has_call) {
        back_end_native_sd(risc_v_reg_ra, risc_v_reg_sp, frame - 8);
    }
}

static inline void back_end_native_epilogue(int frame, bool has_call)
{
    if (has_call) {
        back_end_native_ld(risc_v_reg_ra, risc_v_reg_sp, frame - 8);
    }
    if (frame) {
        back_end_native_addi(risc_v_reg_sp, risc_v_reg_sp, frame);
    }
}

/**********************************************
 **               Entry stub                 **
 **********************************************/

/* _start calls main(), writes the 32-bit result to stdout and
   exits. The result is written instead of being passed to exit(),
   since the exit status is truncated to 8 bits by the kernel. */
static inline void back_end_native_start(uint64_t main_off)
{
    uint64_t at = back_end_seek();

    back_end_native_addi(risc_v_reg_sp, risc_v_reg_sp, -16);
    back_end_native_call((int) (main_off - (at + risc_v_instr_size)));
    back_end_native_sw(back_end_return_reg(), risc_v_reg_sp, 0);

    /* BUG: Ugly syscall API. Currently only immediate is accepted.
     *      To be honest, this is only a stub to test the result.
     *      Remove instead of inventing bizarre mechanisms. */
    back_end_native_li(risc_v_reg_a0, 1); /* stdout */
    back_end_native_addi(risc_v_reg_a1, risc_v_reg_sp, 0);
    back_end_native_li(risc_v_reg_a2, 4);
    back_end_native_li(risc_v_reg_a7, __NR_write);
    back_end_native_ecall();

    back_end_native_syscall_1(__NR_exit, 0);
}

#endif // WEAK_COMPILER_BACKEND_RISC_V_H
