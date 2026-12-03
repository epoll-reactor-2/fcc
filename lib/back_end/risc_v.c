/* risc_v.c - RISC-V encoding.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "back_end/back_end.h"
#include "util/unreachable.h"
#include <asm-generic/unistd.h>

/**********************************************
 **            Scratch registers             **
 **********************************************/

/* Materializing an immediate which does not fit the instruction
   needs a register. Everything but `t0` and `t1` either holds a
   value of the function being generated (the register allocator
   owns the `s*` pool) or belongs to the calling convention, so
   those two are the only ones free to be taken, and only for the
   duration of a single instruction.

   `t0` is also `back_end_reg_scratch`, which the code generator
   may be using as an operand of the very instruction being
   encoded, hence the fallback. */
static int scratch_reg(int rds, int r)
{
    if (r == risc_v_reg_t0 || rds == risc_v_reg_t0)
        return risc_v_reg_t1;

    return risc_v_reg_t0;
}

/**********************************************
 **            RISC-V encoding               **
 **********************************************/

static void write_uint32_le_m(void *addr, uint32_t v)
{
    uint8_t *mem = (uint8_t *) addr;
    mem[0] = (v      ) & 0xFF;
    mem[1] = (v >>  8) & 0xFF;
    mem[2] = (v >> 16) & 0xFF;
    mem[3] = (v >> 24) & 0xFF;
}

static bool risc_v_is_valid_imm(int32_t imm)
{
    return (((int32_t) (((uint32_t) imm) << 20)) >> 20) == imm;
}

static void risc_v_20_imm_op(uint32_t op, int32_t reg, int32_t imm)
{
    uint8_t code[4] = {0};
    write_uint32_le_m(code, op | (reg << 7) | (imm & 0xFFFFF000));
    put(code, 4);
}

static void risc_v_jal(int reg, int off)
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
    put(u.code, 4);
}

static void risc_v_b_op(int op, int rs1, int rs2, int off)
{
    uint32_t imm = (uint32_t) off;
    uint8_t  code[4] = {0};

    write_uint32_le_m(
        code,
          (uint32_t) op
        | (((imm >> 11) & 0x1 ) <<  7)
        | (((imm >>  1) & 0xF ) <<  8)
        | (((uint32_t) rs1 & 0x1F) << 15)
        | (((uint32_t) rs2 & 0x1F) << 20)
        | (((imm >>  5) & 0x3F) << 25)
        | (((imm >> 12) & 0x1 ) << 31)
    );
    put(code, 4);
}

/* Load [31:12] bits of the register from 20-bit imm, signextend & zero lower bits */
static void risc_v_lui(int32_t reg, int32_t imm)
{
    risc_v_20_imm_op(0x37, reg, imm);
}

/* Load PC + [31:12] imm to register */
unused static void risc_v_auipc(int32_t reg, int32_t imm)
{
    risc_v_20_imm_op(0x17, reg, imm);
}

static void risc_v_r_op(int op, int rds, int r1, int r2)
{
    uint8_t code[4] = {0};
    write_uint32_le_m(code, op | (rds << 7) | (r1 << 15) | (r2 << 20));
    put(code, 4);
}

/* I-type operation (sign-extended 12-bit immediate) */
static void risc_v_i_op_internal(int op, int rds, int r, uint32_t imm)
{
    uint8_t code[4];
    write_uint32_le_m(code, op | (rds << 7) | (r << 15) | (((uint32_t) imm) << 20));
    put(code, 4);
}

static void risc_v_s_op_internal(int op, int reg, int addr, int off)
{
    uint8_t code[4];
    write_uint32_le_m(
        code, op
            | ((off  & 0x1F)    <<  7)
            | ( addr            << 15)
            | ( reg             << 20)
            | ( ((uint32_t) off >>  5) << 25)
    );
    put(code, 4);
}

static void risc_v_native_setreg32s(int reg, int imm);

static void risc_v_s_op(int op, int reg, int addr, int off)
{
    if (risc_v_is_valid_imm(off)) {
        risc_v_s_op_internal(op, reg, addr, off);
        return;
    }

    /* Form the address in a scratch register and store at
       offset 0 of it. */
    int rtmp = scratch_reg(reg, addr);

    risc_v_native_setreg32s(rtmp, off);
    risc_v_r_op(risc_v_R_add, rtmp, rtmp, addr);
    risc_v_s_op_internal(op, reg, rtmp, 0);
}

/* Set native register reg to sign-extended 32-bit imm */
static void risc_v_native_setreg32s(int reg, int imm)
{
    if (!risc_v_is_valid_imm(imm)) {
        /* Upper 20 bits aren't sign-extension. */
        if (imm & 0x800)
            /* Lower 12-bit part will sign-extend and subtract 0x1000 from LUI value */
            imm += 0x1000;
        risc_v_lui(reg, imm);
        if ((imm & 0xFFF) != 0) {
            risc_v_i_op_internal(risc_v_I_addi, reg, reg, imm & 0xFFF);
        }
    } else {
        risc_v_i_op_internal(risc_v_I_addi, reg, risc_v_reg_zero, imm & 0xFFF);
    }
}

unused static void risc_v_native_setreg32(int reg, int imm)
{
    risc_v_native_setreg32s(reg, imm);
}

static int risc_v_i_to_r(int op)
{
    return op | 0x20;
}

static int risc_v_is_load_op(int op)
{
    return (op & 0xFF) == 0x03;
}

static int64_t sign_extend(uint64_t val, uint8_t bits)
{
    return ((int64_t)(val << (64 - bits))) >> (64 - bits);
}

static void risc_v_i_op(int op, int rds, int r, int32_t imm)
{
    if (risc_v_is_valid_imm(imm)) {
        risc_v_i_op_internal(op, rds, r, imm);
    } else if (!risc_v_is_load_op(op)) {
        if ((op == risc_v_I_addi || op == risc_v_I_addiw) && risc_v_is_valid_imm(imm >> 1)) {
            /* Lower to two consequent addi. */
            risc_v_i_op_internal(op, rds, r, imm >> 1);
            risc_v_i_op_internal(op, rds, rds, imm - (imm >> 1));
        } else {
            /* Materialize the immediate, then use the R-type
               flavour of the operation. */
            int rtmp = scratch_reg(rds, r);

            risc_v_native_setreg32(rtmp, imm);
            risc_v_r_op(risc_v_i_to_r(op), rds, r, rtmp);
        }
    } else {
        /* Load from an offset which does not fit: add its upper
           part to the base and keep the lower part in the
           instruction. */
        int32_t imm_lo = sign_extend(imm, 12);
        int     rtmp   = scratch_reg(rds, r);

        risc_v_lui(rtmp, imm - imm_lo);
        risc_v_r_op(risc_v_R_add, rtmp, rtmp, r);
        risc_v_i_op_internal(op, rds, rtmp, imm_lo);
    }
}

/**********************************************
 **        Floating point encoding           **
 **********************************************/

static void risc_v_fp_r_op(uint32_t op, int rd, int rs1, int rs2)
{
    uint8_t code[4] = {0};

    write_uint32_le_m(
        code,
          op
        | (((uint32_t) rd  & 0x1F) <<  7)
        | (((uint32_t) rs1 & 0x1F) << 15)
        | (((uint32_t) rs2 & 0x1F) << 20)
    );
    put(code, 4);
}

/**********************************************
 **         Generic instructions             **
 **********************************************/

int back_end_return_reg()
{
    return risc_v_reg_a0;
}

int back_end_arg_reg(int idx)
{
    return risc_v_reg_a0 + idx;
}

void back_end_native_add(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_add, dst, reg1, reg2);
}

void back_end_native_addi(int dst, int reg1, int imm)
{
    risc_v_i_op(risc_v_I_addi, dst, reg1, imm);
}

void back_end_native_addiw(int dst, int reg1, int imm)
{
    risc_v_i_op(risc_v_I_addiw, dst, reg1, imm);
}

void back_end_native_sub(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_sub, dst, reg1, reg2);
}

void back_end_native_div(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_M_div, dst, reg1, reg2);
}

void back_end_native_mul(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_M_mul, dst, reg1, reg2);
}

void back_end_native_xor(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_xor, dst, reg1, reg2);
}

void back_end_native_and(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_and, dst, reg1, reg2);
}

void back_end_native_or(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_or, dst, reg1, reg2);
}

void back_end_native_sra(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_sra, dst, reg1, reg2);
}

void back_end_native_srl(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_srl, dst, reg1, reg2);
}

void back_end_native_xori(int dst, int reg1, int imm)
{
    risc_v_i_op(risc_v_I_xori, dst, reg1, imm);
}

void back_end_native_sll(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_sll, dst, reg1, reg2);
}

void back_end_native_mod(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_M_mod, dst, reg1, reg2);
}

void back_end_native_slt(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_slt, dst, reg1, reg2);
}

void back_end_native_sltu(int dst, int reg1, int reg2)
{
    risc_v_r_op(risc_v_R_sltu, dst, reg1, reg2);
}

void back_end_native_slti(int dst, int reg1, int imm)
{
    risc_v_i_op(risc_v_I_slti, dst, reg1, imm);
}

void back_end_native_sltiu(int dst, int reg1, int imm)
{
    risc_v_i_op(risc_v_I_sltiu, dst, reg1, imm);
}

void back_end_native_andi(int dst, int reg1, int imm)
{
    risc_v_i_op(risc_v_I_andi, dst, reg1, imm);
}

void back_end_native_slli(int dst, int reg1, int imm)
{
    risc_v_i_op(risc_v_I_slli, dst, reg1, imm);
}

void back_end_native_ori(int dst, int reg1, int imm)
{
    risc_v_i_op(risc_v_I_ori, dst, reg1, imm);
}

void back_end_native_mv(int dst, int reg1)
{
    risc_v_i_op_internal(risc_v_I_addi, dst, reg1, 0);
}

void back_end_native_snez(int dst, int reg1)
{
    risc_v_r_op(risc_v_R_sltu, dst, risc_v_reg_zero, reg1);
}

void back_end_native_seqz(int dst, int reg1)
{
    risc_v_i_op(risc_v_I_sltiu, dst, reg1, 1);
}

void back_end_native_sext_w(int dst, int reg1)
{
    risc_v_i_op_internal(risc_v_I_addiw, dst, reg1, 0);
}

int back_end_instr_size()
{
    return 4;
}

int back_end_jmp_size()
{
    return 4;
}

int back_end_branch_size()
{
    return 4;
}

void back_end_native_li(int dst, int imm)
{
    risc_v_native_setreg32s(dst, imm);
}

int back_end_float_return_reg()
{
    return risc_v_reg_fa0;
}

int back_end_float_arg_reg(int idx)
{
    return risc_v_reg_fa0 + idx;
}

void back_end_native_flw(int fdst, int addr, int off)
{
    risc_v_i_op(risc_v_F_flw, fdst, addr, off);
}

void back_end_native_fsw(int fsrc, int addr, int off)
{
    risc_v_s_op(risc_v_F_fsw, fsrc, addr, off);
}

void back_end_native_fadd(int fdst, int freg1, int freg2)
{
    risc_v_fp_r_op(risc_v_F_fadd_s, fdst, freg1, freg2);
}

void back_end_native_fsub(int fdst, int freg1, int freg2)
{
    risc_v_fp_r_op(risc_v_F_fsub_s, fdst, freg1, freg2);
}

void back_end_native_fmul(int fdst, int freg1, int freg2)
{
    risc_v_fp_r_op(risc_v_F_fmul_s, fdst, freg1, freg2);
}

void back_end_native_fdiv(int fdst, int freg1, int freg2)
{
    risc_v_fp_r_op(risc_v_F_fdiv_s, fdst, freg1, freg2);
}

void back_end_native_feq(int dst, int freg1, int freg2)
{
    risc_v_fp_r_op(risc_v_F_feq_s, dst, freg1, freg2);
}

void back_end_native_flt(int dst, int freg1, int freg2)
{
    risc_v_fp_r_op(risc_v_F_flt_s, dst, freg1, freg2);
}

void back_end_native_fle(int dst, int freg1, int freg2)
{
    risc_v_fp_r_op(risc_v_F_fle_s, dst, freg1, freg2);
}

void back_end_native_fmv_w_x(int fdst, int reg)
{
    risc_v_fp_r_op(risc_v_F_fmv_w_x, fdst, reg, 0);
}

void back_end_native_fmv_x_w(int dst, int freg)
{
    risc_v_fp_r_op(risc_v_F_fmv_x_w, dst, freg, 0);
}

void back_end_native_fmv(int fdst, int freg)
{
    risc_v_fp_r_op(risc_v_F_fsgnj_s, fdst, freg, freg);
}

void back_end_native_fli(int fdst, int bits)
{
    back_end_native_li(back_end_reg_scratch, bits);
    risc_v_fp_r_op(risc_v_F_fmv_w_x, fdst, back_end_reg_scratch, 0);
}

void back_end_native_fzero(int fdst)
{
    risc_v_fp_r_op(risc_v_F_fmv_w_x, fdst, risc_v_reg_zero, 0);
}

void back_end_native_fcvt_s_w(int fdst, int reg)
{
    risc_v_fp_r_op(risc_v_F_fcvt_s_w, fdst, reg, 0);
}

void back_end_native_fcvt_w_s(int dst, int freg)
{
    risc_v_fp_r_op(risc_v_F_fcvt_w_s, dst, freg, 0);
}

void back_end_native_lb(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lb, dst, addr, off);
}

void back_end_native_lbu(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lbu, dst, addr, off);
}

void back_end_native_lh(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lh, dst, addr, off);
}

void back_end_native_lhu(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lhu, dst, addr, off);
}

void back_end_native_lw(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lw, dst, addr, off);
}

void back_end_native_lwu(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_lwu, dst, addr, off);
}

void back_end_native_ld(int dst, int addr, int off)
{
     risc_v_i_op(risc_v_I_ld, dst, addr, off);
}

void back_end_native_sb(int dst, int addr, int off)
{
    risc_v_s_op(risc_v_S_sb, dst, addr, off);
}

void back_end_native_sh(int dst, int addr, int off)
{
    risc_v_s_op(risc_v_S_sh, dst, addr, off);
}

void back_end_native_sw(int dst, int addr, int off)
{
    risc_v_s_op(risc_v_S_sw, dst, addr, off);
}

void back_end_native_sd(int dst, int addr, int off)
{
    risc_v_s_op(risc_v_S_sd, dst, addr, off);
}

void back_end_native_load_reg(int dst, int addr, int off)
{
    risc_v_i_op(risc_v_I_ld, dst, addr, off);
}

void back_end_native_store_reg(int src, int addr, int off)
{
    risc_v_s_op(risc_v_S_sd, src, addr, off);
}

void back_end_native_load_freg(int fdst, int addr, int off)
{
    risc_v_i_op(risc_v_F_flw, fdst, addr, off);
}

void back_end_native_store_freg(int fsrc, int addr, int off)
{
    risc_v_s_op(risc_v_F_fsw, fsrc, addr, off);
}

void back_end_native_ret()
{
    risc_v_i_op(risc_v_I_jalr, risc_v_reg_zero, risc_v_reg_ra, 0);
}

void back_end_native_call(int off)
{
    risc_v_jal(risc_v_reg_ra, off);
}

void back_end_native_jmp(int off)
{
    risc_v_jal(risc_v_reg_zero, off);
}

void back_end_native_beq(int reg1, int reg2, int off)
{
    risc_v_b_op(risc_v_B_beq, reg1, reg2, off);
}

void back_end_native_bne(int reg1, int reg2, int off)
{
    risc_v_b_op(risc_v_B_bne, reg1, reg2, off);
}

void back_end_native_beqz(int reg, int off)
{
    risc_v_b_op(risc_v_B_beq, reg, risc_v_reg_zero, off);
}

void back_end_native_ecall()
{
    uint8_t code[4] = {0};
    write_uint32_le_m(code, risc_v_I_ecall);
    put(code, 4);
}

void back_end_native_jmp_reg(int reg)
{
    risc_v_i_op(risc_v_I_jalr, risc_v_reg_zero, reg, 0);
}

void back_end_native_syscall_0(int syscall)
{
    back_end_native_li(risc_v_reg_a7, syscall);

    uint8_t code[4] = { risc_v_I_ecall, 0x00, 0x00, 0x00 };
    put(code, 4);
}

void back_end_native_syscall_1(int syscall, int _1)
{
    back_end_native_li(risc_v_reg_a0, _1);
    back_end_native_syscall_0(syscall);
}

void back_end_native_syscall_2(int syscall, int _1, int _2)
{
    back_end_native_li(risc_v_reg_a1, _2);
    back_end_native_syscall_1(syscall, _1);
}

void back_end_native_syscall_3(int syscall, int _1, int _2, int _3)
{
    back_end_native_li(risc_v_reg_a2, _3);
    back_end_native_syscall_2(syscall, _1, _2);
}

void back_end_native_syscall_4(int syscall, int _1, int _2, int _3, int _4)
{
    back_end_native_li(risc_v_reg_a3, _4);
    back_end_native_syscall_3(syscall, _1, _2, _3);
}

void back_end_native_syscall_5(int syscall, int _1, int _2, int _3, int _4, int _5)
{
    back_end_native_li(risc_v_reg_a4, _5);
    back_end_native_syscall_4(syscall, _1, _2, _3, _4);
}

void back_end_native_syscall_6(int syscall, int _1, int _2, int _3, int _4, int _5, int _6)
{
    back_end_native_li(risc_v_reg_a5, _6);
    back_end_native_syscall_5(syscall, _1, _2, _3, _4, _5);
}

static int align_to_16_bytes(int num)
{
    return (num + 15) & ~15;
}

void back_end_native_prologue(int stack_usage)
{
    int extra_stack_usage = align_to_16_bytes(stack_usage);

    back_end_native_addi(risc_v_reg_sp, risc_v_reg_sp, -(extra_stack_usage + 16));
    back_end_native_sd(risc_v_reg_ra, risc_v_reg_sp,    (extra_stack_usage +  8));
    back_end_native_sd(risc_v_reg_s0, risc_v_reg_sp,    (extra_stack_usage +  0));
    back_end_native_addi(risc_v_reg_s0, risc_v_reg_sp,  (extra_stack_usage + 16));
}

void back_end_native_epilogue(int stack_usage)
{
    int extra_stack_usage = align_to_16_bytes(stack_usage);

    back_end_native_ld(risc_v_reg_ra, risc_v_reg_sp,   (extra_stack_usage +  8));
    back_end_native_ld(risc_v_reg_s0, risc_v_reg_sp,   (extra_stack_usage +  0));
    back_end_native_addi(risc_v_reg_sp, risc_v_reg_sp, (extra_stack_usage + 16));
}

/**********************************************
 **               Entry stub                 **
 **********************************************/

/* _start calls main(), writes the 32-bit result to stdout and
   exits. The result is written instead of being passed to exit(),
   since the exit status is truncated to 8 bits by the kernel. */
void back_end_native_start(uint64_t main_off)
{
    uint64_t at = back_end_seek();

    back_end_native_addi(risc_v_reg_sp, risc_v_reg_sp, -16);
    back_end_native_call((int) (main_off - (at + back_end_instr_size())));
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

    if (back_end_seek() - at != back_end_start_size) {
        weak_fatal_error(
            "_start stub size mismatch: %lu != %d",
            back_end_seek() - at, back_end_start_size
        );
    }
}
