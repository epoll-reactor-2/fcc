/* x86_64.h - x86-64 backend.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_X86_64_H
#define WEAK_COMPILER_BACKEND_X86_64_H

#include "back_end/back_end.h"
#include "util/compiler.h"
#include "util/mem.h"
#include <stdbool.h>
#include <stdint.h>

#define x86_64_reg_rax             0
#define x86_64_reg_rcx             1 // 4 arg
#define x86_64_reg_rdx             2 // 3 arg
#define x86_64_reg_rbx             3
#define x86_64_reg_rsp             4
#define x86_64_reg_rbp             5
#define x86_64_reg_rsi             6 // 2 arg
#define x86_64_reg_rdi             7 // 1 arg
#define x86_64_reg_r8              8 // 5 arg
#define x86_64_reg_r9              9 // 6 arg
#define x86_64_reg_r10            10
#define x86_64_reg_r11            11
#define x86_64_reg_r12            12
#define x86_64_reg_r13            13
#define x86_64_reg_r14            14
#define x86_64_reg_r15            15

#define x86_64_reg_sse_xmm0        0
#define x86_64_reg_sse_xmm1        1
#define x86_64_reg_sse_xmm2        2
#define x86_64_reg_sse_xmm3        3
#define x86_64_reg_sse_xmm4        4
#define x86_64_reg_sse_xmm5        5
#define x86_64_reg_sse_xmm6        6
#define x86_64_reg_sse_xmm7        7
#define x86_64_reg_sse_xmm8        8
#define x86_64_reg_sse_xmm9        9
#define x86_64_reg_sse_xmm10      10
#define x86_64_reg_sse_xmm11      11
#define x86_64_reg_sse_xmm12      12
#define x86_64_reg_sse_xmm13      13
#define x86_64_reg_sse_xmm14      14
#define x86_64_reg_sse_xmm15      15

#define x86_64_reg_tmp            x86_64_reg_r10

#define x86_64_rex              0x40
#define x86_64_rex_w            0x48
#define x86_64_rex_r            0x44
#define x86_64_rex_x            0x42
#define x86_64_rex_b            0x41

#define x86_64_prefix_16        0x66

/* 1-byte, 1-reg */
#define x86_64_i_push           0x50
#define x86_64_i_pop            0x58
#define x86_64_i_mov_imm        0xB8

/* 2-reg */
#define x86_64_i_add            0x01
#define x86_64_i_or_b           0x08
#define x86_64_i_or             0x09
#define x86_64_i_and_b          0x20
#define x86_64_i_and            0x21
#define x86_64_i_sub            0x29
#define x86_64_i_xor            0x31
#define x86_64_i_cmp            0x39
#define x86_64_i_test           0x85
#define x86_64_i_mov_r_m_b      0x88
#define x86_64_i_mov_r_m        0x89
#define x86_64_i_mov_m_r        0x8B
#define x86_64_i_lea            0x8D
#define x86_64_i_movsxd         0x63

/* 2-reg, 0f prefix */
#define x86_64_i_imul_2reg      0x0FAF
#define x86_64_i_movsxb         0x0FBE
#define x86_64_i_movsxw         0x0FBF
#define x86_64_i_movzxb         0x0FB6
#define x86_64_i_movzxw         0x0FB7
#define x86_64_i_setcc          0x0F90
#define x86_64_i_syscall        0x0F05

/* reg + imm */
#define x86_64_i_add_imm        0xC0
#define x86_64_i_or_imm         0xC8
#define x86_64_i_and_imm        0xE0
#define x86_64_i_xor_imm        0xF0
#define x86_64_i_cmp_imm        0xF8
#define x86_64_imm_op           0x81
#define x86_64_imm_op_b         0x83
#define x86_64_i_mov_m_imm      0xC7
#define x86_64_i_mov_m_imm_b    0xC6

#define x86_64_i_shift_imm      0xC1
#define x86_64_i_1reg           0xF7
#define x86_64_i_sll            0xE0
#define x86_64_i_srl            0xE8
#define x86_64_i_sra            0xF8
#define x86_64_i_neg            0xD8
#define x86_64_i_not            0xD0
#define x86_64_i_idiv           0xF8
#define x86_64_i_div            0xF0
#define x86_64_i_cqo            0x99

#define x86_64_i_ret            0xC3
#define x86_64_i_call           0xE8
/** call *reg, opcode extension is 2. */
#define x86_64_i_call_rm        0xFF
#define x86_64_i_call_rm_ext    2
#define x86_64_i_jmp            0xE9
#define x86_64_i_jmp_short      0xEB
#define x86_64_i_jcc_short      0x70
#define x86_64_i_jcc            0x0F80
#define x86_64_i_jmp_reg        0xFF
#define x86_64_i_jmp_reg_ext    0x04

#define x86_64_cc_b             0x02
#define x86_64_cc_ae            0x03
#define x86_64_cc_e             0x04
#define x86_64_cc_ne            0x05
#define x86_64_cc_be            0x06
#define x86_64_cc_a             0x07
#define x86_64_cc_p             0x0A
#define x86_64_cc_np            0x0B
#define x86_64_cc_l             0x0C
#define x86_64_cc_ge            0x0D
#define x86_64_cc_le            0x0E
#define x86_64_cc_g             0x0F

/* Memory operand offset */
#define x86_64_mem_off_b        0x40
#define x86_64_mem_off_w        0x80
#define x86_64_mem_sib          0x04
#define x86_64_mem_sib_rsp      0x24

#define x86_64_vex_3            0xC4
#define x86_64_vex_ri           0x80
#define x86_64_vex_xi           0x40
#define x86_64_vex_bi           0x20
#define x86_64_vex_w            0x80
#define x86_64_vex_map_0f       0x01
#define x86_64_vex_map_0f38     0x02
#define x86_64_vex_pp_none      0x00
#define x86_64_vex_pp_66        0x01
#define x86_64_vex_pp_f3        0x02
#define x86_64_vex_pp_f2        0x03
#define x86_64_2regs            0xC0

#define x86_64_v_shift          0xF7
#define x86_64_v_movss_load     0x10
#define x86_64_v_movss_store    0x11
#define x86_64_v_movaps         0x28
#define x86_64_v_cvtsi2ss       0x2A
#define x86_64_v_cvttss2si      0x2C
#define x86_64_v_cvtss2sd       0x5A
#define x86_64_v_ucomiss        0x2E
#define x86_64_v_xorps          0x57
#define x86_64_v_addss          0x58
#define x86_64_v_mulss          0x59
#define x86_64_v_subss          0x5C
#define x86_64_v_divss          0x5E
#define x86_64_v_movd_x_r       0x6E
#define x86_64_v_movd_r_x       0x7E

#define x86_64_jmp_size            5
#define x86_64_test_size           3
#define x86_64_cmp_size            3
#define x86_64_jcc_short_size      2
#define x86_64_jcc_size            6

#define x86_64_sys_write           1
#define x86_64_sys_exit           60

static inline void x86_64_put_byte(uint8_t byte)
{
    back_end_put(&byte, 1);
}

static inline void x86_64_put_imm16(int32_t imm)
{
    uint8_t code[2] = {
        imm & 0xFF, (imm >> 8) & 0xFF
    };
    back_end_put(code, 2);
}

static inline void x86_64_put_imm32(int32_t imm)
{
    uint8_t code[4];
    write_uint32_le_m(code, imm);
    back_end_put(code, 4);
}

static inline void x86_64_put_op(uint32_t op)
{
    if (op > 0xFF) {
        x86_64_put_byte(op >> 8);
    }
    x86_64_put_byte(op & 0xFF);
}

static inline void x86_64_put_rex(bool w, int32_t reg, int32_t rm, bool byte)
{
    uint8_t rex = x86_64_rex;
    if (w)                    { rex |= x86_64_rex_w; }
    if (reg >= x86_64_reg_r8) { rex |= x86_64_rex_r; }
    if (rm  >= x86_64_reg_r8) { rex |= x86_64_rex_b; }
    if (rex != x86_64_rex || byte) {
        x86_64_put_byte(rex);
    }
}

static inline bool x86_64_is_byte_imm(int32_t imm)
{
    return imm == (int32_t) (int8_t) imm;
}

static inline void x86_64_memory_ref(int32_t reg, int32_t addr, int32_t off)
{
    uint8_t code[6] = {
        (addr & 0x7) | ((reg & 0x7) << 3)
    };
    uint8_t insn_size = 1;
    if ((addr & 0x7) == x86_64_reg_rsp) {
        code[1] = x86_64_mem_sib_rsp;
        insn_size++;
    }
    if (!x86_64_is_byte_imm(off)) {
        code[0] |= x86_64_mem_off_w;
        write_uint32_le_m(code + insn_size, off);
        insn_size += 4;
    } else if (off || (addr & 0x7) == x86_64_reg_rbp) {
        code[0] |= x86_64_mem_off_b;
        code[insn_size] = off;
        insn_size++;
    }
    back_end_put(code, insn_size);
}

static inline void x86_64_rr_op(bool w, bool byte, uint32_t op, int32_t reg, int32_t rm)
{
    x86_64_put_rex(w, reg, rm, byte);
    x86_64_put_op(op);
    x86_64_put_byte(x86_64_2regs | ((reg & 0x7) << 3) | (rm & 0x7));
}

static inline void x86_64_rm_op(bool w, bool byte, uint32_t op, int32_t reg, int32_t addr, int32_t off)
{
    x86_64_put_rex(w, reg, addr, byte);
    x86_64_put_op(op);
    x86_64_memory_ref(reg, addr, off);
}

static inline void x86_64_vex_prefix(uint8_t pp, uint8_t map, bool w, int32_t reg, int32_t vvvv, int32_t rm)
{
    uint8_t code[3] = {
        x86_64_vex_3, x86_64_vex_xi | map, ((~vvvv & 0xF) << 3) | pp
    };
    if (reg < x86_64_reg_r8) { code[1] |= x86_64_vex_ri; }
    if (rm  < x86_64_reg_r8) { code[1] |= x86_64_vex_bi; }
    if (w)                   { code[2] |= x86_64_vex_w; }
    back_end_put(code, 3);
}

static inline void x86_64_vex_rr_op(uint8_t pp, uint8_t map, bool w, uint8_t op, int32_t reg, int32_t vvvv, int32_t rm)
{
    x86_64_vex_prefix(pp, map, w, reg, vvvv, rm);
    uint8_t code[2] = {
        op, x86_64_2regs | ((reg & 0x7) << 3) | (rm & 0x7)
    };
    back_end_put(code, 2);
}

static inline void x86_64_vex_rm_op(uint8_t pp, uint8_t op, int32_t reg, int32_t addr, int32_t off)
{
    x86_64_vex_prefix(pp, x86_64_vex_map_0f, 0, reg, 0, addr);
    x86_64_put_byte(op);
    x86_64_memory_ref(reg, addr, off);
}

static inline void x86_64_3reg_shift_op(uint8_t op, int32_t dst, int32_t src1, int32_t src2)
{
    uint8_t pp = x86_64_vex_pp_none;
    switch (op) {
    case x86_64_i_sll: pp = x86_64_vex_pp_66; break;
    case x86_64_i_sra: pp = x86_64_vex_pp_f3; break;
    case x86_64_i_srl: pp = x86_64_vex_pp_f2; break;
    default:
        break;
    }
    x86_64_vex_rr_op(pp, x86_64_vex_map_0f38, 1, x86_64_v_shift, dst, src2, src1);
}

static inline void x86_64_1reg_op(uint8_t op, int32_t reg)
{
    uint8_t code[3] = {
        x86_64_rex_w, x86_64_i_1reg, op | (reg & 0x7)
    };
    if (reg >= x86_64_reg_r8) { code[0] |= x86_64_rex_b; }
    back_end_put(code, 3);
}

static inline void x86_64_2reg_op(uint8_t op, int32_t dst, int32_t src)
{
    uint8_t code[3] = {
        x86_64_rex_w, op, x86_64_2regs | ((src & 0x7) << 3) | (dst & 0x7)
    };
    if (src >= x86_64_reg_r8) { code[0] |= x86_64_rex_r; }
    if (dst >= x86_64_reg_r8) { code[0] |= x86_64_rex_b; }
    back_end_put(code, 3);
}

static inline void x86_64_imm_shift_op(uint8_t op, int32_t reg, uint8_t imm)
{
    uint8_t code[4] = {
        x86_64_rex_w, x86_64_i_shift_imm, op | (reg & 0x7), imm
    };
    if (reg >= x86_64_reg_r8) { code[0] |= x86_64_rex_b; }
    back_end_put(code, 4);
}

static inline void x86_64_lea_addi(int32_t dst, int32_t src, int32_t imm)
{
    x86_64_rm_op(1, 0, x86_64_i_lea, dst, src, imm);
}

static inline void x86_64_lea_add(int32_t dst, int32_t src1, int32_t src2, uint8_t shift)
{
    if (src2 == x86_64_reg_rsp) {
        src2 = src1;
        src1 = x86_64_reg_rsp;
    }
    uint8_t code[5] = {
        x86_64_rex_w, x86_64_i_lea, x86_64_mem_sib | ((dst & 0x7) << 3), (src1 & 0x7) | ((src2 & 0x7) << 3) | (shift << 6), 0x00
    };
    uint8_t insn_size = 4;
    if (dst  >= x86_64_reg_r8) { code[0] |= x86_64_rex_r; }
    if (src1 >= x86_64_reg_r8) { code[0] |= x86_64_rex_b; }
    if (src2 >= x86_64_reg_r8) { code[0] |= x86_64_rex_x; }
    if ((src1 & 0x7) == x86_64_reg_rbp) {
        code[2] |= x86_64_mem_off_b;
        insn_size++;
    }
    back_end_put(code, insn_size);
}

static inline void x86_64_mov(int32_t dst, int32_t src)
{
    if (dst != src) {
        x86_64_2reg_op(x86_64_i_mov_r_m, dst, src);
    }
}

static inline void x86_64_movsxd(int32_t dst, int32_t src)
{
    x86_64_rr_op(1, 0, x86_64_i_movsxd, dst, src);
}

static inline void x86_64_movzxb(int32_t dst, int32_t src)
{
    x86_64_rr_op(0, 1, x86_64_i_movzxb, dst, src);
}

static inline void x86_64_movsxb(int32_t dst, int32_t src)
{
    x86_64_rr_op(1, 1, x86_64_i_movsxb, dst, src);
}

static inline void x86_64_neg(int32_t reg)
{
    x86_64_1reg_op(x86_64_i_neg, reg);
}

static inline void x86_64_3reg_op(uint8_t op, int32_t dst, int32_t src1, int32_t src2)
{
    if (dst == src1) {
        x86_64_2reg_op(op, dst, src2);
    } else if (dst == src2) {
        if (op == x86_64_i_sub) {
            x86_64_neg(src2);
            x86_64_2reg_op(x86_64_i_add, dst, src1);
        } else {
            x86_64_2reg_op(op, dst, src1);
        }
    } else {
        if (op == x86_64_i_add) {
            x86_64_lea_add(dst, src1, src2, 0);
            return;
        }
        x86_64_mov(dst, src1);
        x86_64_2reg_op(op, dst, src2);
    }
}

static inline void x86_64_zero_reg(int32_t reg)
{
    x86_64_2reg_op(x86_64_i_xor, reg, reg);
}

static inline void x86_64_setcc(uint8_t cc, int32_t reg)
{
    x86_64_rr_op(0, 1, x86_64_i_setcc | cc, 0, reg);
}

static inline void x86_64_r_imm_op(uint8_t op, int32_t reg, int32_t imm)
{
    uint8_t code[7] = {
        x86_64_rex_w, x86_64_imm_op, op | (reg & 0x7)
    };
    if (reg >= x86_64_reg_r8) { code[0] |= x86_64_rex_b; }
    uint8_t insn_size = 4;
    if (x86_64_is_byte_imm(imm)) {
        code[1] = x86_64_imm_op_b;
        write_uint8(code + 3, imm);
    } else {
        write_uint32_le_m(code + 3, imm);
        insn_size += 3;
    }
    back_end_put(code, insn_size);
}

static inline void x86_64_2reg_imm_op(uint8_t op, int32_t dst, int32_t src1, int32_t imm)
{
    if (op == x86_64_i_and_imm) {
        if (imm == 0) {
            x86_64_zero_reg(dst);
            return;
        }
        if (imm == 0xFF) {
            x86_64_movzxb(dst, src1);
            return;
        }
    } else if (op == x86_64_i_add_imm && imm && dst != src1) {
        x86_64_lea_addi(dst, src1, imm);
        return;
    }
    x86_64_mov(dst, src1);
    if (op == x86_64_i_xor_imm && imm == -1) {
        x86_64_1reg_op(x86_64_i_not, dst);
    } else if (imm) {
        x86_64_r_imm_op(op, dst, imm);
    }
}

static inline void x86_64_3reg_slt_op(uint8_t cc, int32_t dst, int32_t src1, int32_t src2)
{
    x86_64_2reg_op(x86_64_i_cmp, src1, src2);
    x86_64_setcc(cc, dst);
    x86_64_movzxb(dst, dst);
}

static inline void x86_64_2reg_imm_slt_op(uint8_t cc, int32_t dst, int32_t src1, int32_t imm)
{
    x86_64_r_imm_op(x86_64_i_cmp_imm, src1, imm);
    x86_64_setcc(cc, dst);
    x86_64_movzxb(dst, dst);
}

static inline void x86_64_2reg_zero_op(uint8_t cc, int32_t dst, int32_t src)
{
    x86_64_2reg_op(x86_64_i_test, src, src);
    x86_64_setcc(cc, dst);
    x86_64_movzxb(dst, dst);
}

static inline void x86_64_2reg_imm_shift_op(uint8_t op, int32_t dst, int32_t src1, uint8_t imm)
{
    x86_64_mov(dst, src1);
    if (imm) {
        x86_64_imm_shift_op(op, dst, imm);
    }
}

static inline void x86_64_ret()
{
    x86_64_put_byte(x86_64_i_ret);
}

static inline void x86_64_mul(int32_t dst, int32_t src1, int32_t src2)
{
    if (dst == src1) {
        x86_64_rr_op(1, 0, x86_64_i_imul_2reg, dst, src2);
    } else if (dst == src2) {
        x86_64_rr_op(1, 0, x86_64_i_imul_2reg, dst, src1);
    } else {
        x86_64_mov(dst, src1);
        x86_64_rr_op(1, 0, x86_64_i_imul_2reg, dst, src2);
    }
}

static inline void x86_64_setregw(int32_t reg, uintptr_t imm)
{
    uint8_t code[10] = {
        x86_64_rex_w, x86_64_i_mov_imm | (reg & 0x7)
    };
    if (reg >= x86_64_reg_r8) { code[0] |= x86_64_rex_b; }
    write_uint64_le_m(code + 2, imm);
    back_end_put(code, 10);
}

static inline void x86_64_setreg32s(int32_t reg, int32_t imm)
{
    if (!imm) {
        x86_64_zero_reg(reg);
        return;
    }
    if (imm > 0) {
        x86_64_put_rex(0, 0, reg, 0);
        x86_64_put_byte(x86_64_i_mov_imm | (reg & 0x7));
    } else {
        x86_64_rr_op(1, 0, x86_64_i_mov_m_imm, 0, reg);
    }
    x86_64_put_imm32(imm);
}

static inline uint64_t x86_64_jmp_short_fwd(uint8_t op)
{
    uint64_t at = back_end_seek();
    uint8_t code[2] = {
        op, 0x00
    };
    back_end_put(code, 2);
    return at;
}

static inline void x86_64_jmp_short_land(uint64_t at)
{
    uint64_t end = back_end_seek();
    back_end_seek_set(at + 1);
    x86_64_put_byte(end - at - x86_64_jcc_short_size);
    back_end_seek_set(end);
}

static inline void x86_64_div_rem(bool rem, int32_t dst, int32_t src1, int32_t src2)
{
    x86_64_mov(x86_64_reg_tmp, src2);
    x86_64_mov(x86_64_reg_rax, src1);
    if (rem) {
        x86_64_zero_reg(x86_64_reg_rdx);
    }
    x86_64_r_imm_op(x86_64_i_cmp_imm, x86_64_reg_tmp, -1);
    uint64_t l1 = x86_64_jmp_short_fwd(x86_64_i_jcc_short | (rem ? x86_64_cc_e : x86_64_cc_ne));
    uint64_t l2 = l1;
    if (!rem) {
        x86_64_neg(x86_64_reg_rax);
        l2 = x86_64_jmp_short_fwd(x86_64_i_jmp_short);
        x86_64_jmp_short_land(l1);
    }
    x86_64_put_rex(1, 0, 0, 0);
    x86_64_put_byte(x86_64_i_cqo);
    x86_64_1reg_op(x86_64_i_idiv, x86_64_reg_tmp);
    x86_64_jmp_short_land(l2);
    x86_64_mov(dst, rem ? x86_64_reg_rdx : x86_64_reg_rax);
}

/* Unsigned division: rdx is zero instead of sign of rax,
   no overflow is possible. */
static inline void x86_64_udiv_rem(bool rem, int32_t dst, int32_t src1, int32_t src2)
{
    x86_64_mov(x86_64_reg_tmp, src2);
    x86_64_mov(x86_64_reg_rax, src1);
    x86_64_zero_reg(x86_64_reg_rdx);
    x86_64_1reg_op(x86_64_i_div, x86_64_reg_tmp);
    x86_64_mov(dst, rem ? x86_64_reg_rdx : x86_64_reg_rax);
}

static inline void x86_64_rel32_op(uint32_t op, int32_t off)
{
    uint64_t at = back_end_seek();
    x86_64_put_op(op);
    x86_64_put_imm32(off - (int32_t) (back_end_seek() - at + 4));
}

static inline void x86_64_branch(uint8_t cc, int32_t reg, int32_t off)
{
    x86_64_2reg_op(x86_64_i_test, reg, reg);
    uint8_t code[2] = {
        x86_64_i_jcc_short | cc, off - x86_64_test_size - x86_64_jcc_short_size
    };
    back_end_put(code, 2);
}

static inline void x86_64_branch_far(uint8_t cc, int32_t reg, int32_t off)
{
    x86_64_2reg_op(x86_64_i_test, reg, reg);
    x86_64_rel32_op(x86_64_i_jcc | cc, off - x86_64_test_size);
}

/* Floating point values in registers are binary64, `float`
   is converted on loads and stores. */
static inline void x86_64_ucomisd(int32_t src1, int32_t src2)
{
    x86_64_vex_rr_op(x86_64_vex_pp_66, x86_64_vex_map_0f, 0, x86_64_v_ucomiss, src1, 0, src2);
}

static inline void x86_64_fcmp(uint8_t cc, int32_t dst, int32_t src1, int32_t src2)
{
    x86_64_ucomisd(src1, src2);
    x86_64_setcc(cc, dst);
    x86_64_movzxb(dst, dst);
}

static inline void x86_64_fcmp_eq(bool eq, int32_t dst, int32_t src1, int32_t src2)
{
    x86_64_ucomisd(src1, src2);
    x86_64_setcc(eq ? x86_64_cc_np : x86_64_cc_p, x86_64_reg_tmp);
    x86_64_setcc(eq ? x86_64_cc_e : x86_64_cc_ne, dst);
    x86_64_rr_op(0, 1, eq ? x86_64_i_and_b : x86_64_i_or_b, x86_64_reg_tmp, dst);
    x86_64_movzxb(dst, dst);
}

static inline void x86_64_fp_op(uint8_t op, int32_t fdst, int32_t src1, int32_t src2)
{
    x86_64_vex_rr_op(x86_64_vex_pp_f2, x86_64_vex_map_0f, 0, op, fdst, src1, src2);
}

/**********************************************
 **            ISA-agnostic API              **
 **********************************************/

static const int back_end_reg_pool[] = {
    x86_64_reg_rbx, x86_64_reg_rbp,
    x86_64_reg_r12, x86_64_reg_r13,
    x86_64_reg_r14, x86_64_reg_r15
};

static const int back_end_freg_pool[] = {
    x86_64_reg_sse_xmm8,  x86_64_reg_sse_xmm9,
    x86_64_reg_sse_xmm10, x86_64_reg_sse_xmm11,
    x86_64_reg_sse_xmm12, x86_64_reg_sse_xmm13,
    x86_64_reg_sse_xmm14, x86_64_reg_sse_xmm15
};

static const int x86_64_arg_regs[] = {
    x86_64_reg_rdi, x86_64_reg_rsi,
    x86_64_reg_rdx, x86_64_reg_rcx,
    x86_64_reg_r8,  x86_64_reg_r9
};

#define back_end_reg_pool_size          __weak_array_size(back_end_reg_pool)
#define back_end_freg_pool_size         __weak_array_size(back_end_freg_pool)

#define back_end_reg_pool_callee_saved  1
#define back_end_freg_pool_callee_saved 0

#define back_end_reg_scratch            x86_64_reg_r11
#define back_end_reg_sp                 x86_64_reg_rsp

#define back_end_little_endian          1

#define back_end_reg_save_bytes         8
#define back_end_freg_save_bytes        8

#define back_end_max_call_args          6
/** Offset of stack arguments from stack pointer at entry
    (return address is there). */
#define back_end_incoming_args_off      8
/* Offset of 32-bit relative address in call instruction. */
#define back_end_call_rel_off           1
#define back_end_max_float_call_args    8
#define back_end_max_symbols            65536
#define back_end_max_instrs             65536

#define back_end_branch_min_off     (-128 + x86_64_test_size + x86_64_jcc_short_size)
#define back_end_branch_max_off     ( 127 + x86_64_test_size + x86_64_jcc_short_size)

/**********************************************
 **         Generic instructions             **
 **********************************************/

static inline int back_end_return_reg()
{
    return x86_64_reg_rax;
}

static inline int back_end_arg_reg(int idx)
{
    return x86_64_arg_regs[idx];
}

static inline void back_end_native_add(int dst, int src1, int src2)
{
    x86_64_3reg_op(x86_64_i_add, dst, src1, src2);
}

static inline void back_end_native_addi(int dst, int src1, int imm)
{
    x86_64_2reg_imm_op(x86_64_i_add_imm, dst, src1, imm);
}

static inline void back_end_native_addiw(int dst, int src1, int imm)
{
    x86_64_2reg_imm_op(x86_64_i_add_imm, dst, src1, imm);
    x86_64_movsxd(dst, dst);
}

static inline void back_end_native_sub(int dst, int src1, int src2)
{
    x86_64_3reg_op(x86_64_i_sub, dst, src1, src2);
}

static inline void back_end_native_div(int dst, int src1, int src2)
{
    x86_64_div_rem(0, dst, src1, src2);
}

static inline void back_end_native_mul(int dst, int src1, int src2)
{
    x86_64_mul(dst, src1, src2);
}

static inline void back_end_native_xor(int dst, int src1, int src2)
{
    x86_64_3reg_op(x86_64_i_xor, dst, src1, src2);
}

static inline void back_end_native_and(int dst, int src1, int src2)
{
    x86_64_3reg_op(x86_64_i_and, dst, src1, src2);
}

static inline void back_end_native_or(int dst, int src1, int src2)
{
    x86_64_3reg_op(x86_64_i_or, dst, src1, src2);
}

static inline void back_end_native_sra(int dst, int src1, int src2)
{
    x86_64_3reg_shift_op(x86_64_i_sra, dst, src1, src2);
}

static inline void back_end_native_srl(int dst, int src1, int src2)
{
    x86_64_3reg_shift_op(x86_64_i_srl, dst, src1, src2);
}

static inline void back_end_native_xori(int dst, int src1, int imm)
{
    x86_64_2reg_imm_op(x86_64_i_xor_imm, dst, src1, imm);
}

static inline void back_end_native_sll(int dst, int src1, int src2)
{
    x86_64_3reg_shift_op(x86_64_i_sll, dst, src1, src2);
}

static inline void back_end_native_mod(int dst, int src1, int src2)
{
    x86_64_div_rem(1, dst, src1, src2);
}

static inline void back_end_native_divu(int dst, int src1, int src2)
{
    x86_64_udiv_rem(0, dst, src1, src2);
}

static inline void back_end_native_modu(int dst, int src1, int src2)
{
    x86_64_udiv_rem(1, dst, src1, src2);
}

static inline void back_end_native_slt(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_l, dst, src1, src2);
}

static inline void back_end_native_sltu(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_b, dst, src1, src2);
}

static inline void back_end_native_slti(int dst, int src1, int imm)
{
    x86_64_2reg_imm_slt_op(x86_64_cc_l, dst, src1, imm);
}

static inline void back_end_native_sltiu(int dst, int src1, int imm)
{
    x86_64_2reg_imm_slt_op(x86_64_cc_b, dst, src1, imm);
}

static inline void back_end_native_andi(int dst, int src1, int imm)
{
    x86_64_2reg_imm_op(x86_64_i_and_imm, dst, src1, imm);
}

static inline void back_end_native_slli(int dst, int src1, int imm)
{
    x86_64_2reg_imm_shift_op(x86_64_i_sll, dst, src1, imm);
}

static inline void back_end_native_ori(int dst, int src1, int imm)
{
    x86_64_2reg_imm_op(x86_64_i_or_imm, dst, src1, imm);
}

static inline void back_end_native_mv(int dst, int src)
{
    x86_64_mov(dst, src);
}

static inline void back_end_native_snez(int dst, int src1)
{
    x86_64_2reg_zero_op(x86_64_cc_ne, dst, src1);
}

static inline void back_end_native_seqz(int dst, int src1)
{
    x86_64_2reg_zero_op(x86_64_cc_e, dst, src1);
}

static inline void back_end_native_sgt(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_g, dst, src1, src2);
}

static inline void back_end_native_sle(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_le, dst, src1, src2);
}

static inline void back_end_native_sge(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_ge, dst, src1, src2);
}

static inline void back_end_native_sgtu(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_a, dst, src1, src2);
}

static inline void back_end_native_sleu(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_be, dst, src1, src2);
}

static inline void back_end_native_sgeu(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_ae, dst, src1, src2);
}

static inline void back_end_native_seq(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_e, dst, src1, src2);
}

static inline void back_end_native_sne(int dst, int src1, int src2)
{
    x86_64_3reg_slt_op(x86_64_cc_ne, dst, src1, src2);
}

static inline void back_end_native_sext_w(int dst, int src1)
{
    x86_64_movsxd(dst, src1);
}

static inline void back_end_native_sext_b(int dst, int src1)
{
    x86_64_movsxb(dst, src1);
}

static inline void back_end_native_sext_h(int dst, int src1)
{
    x86_64_rr_op(1, 0, x86_64_i_movsxw, dst, src1);
}

/* Zero-extend the lowest 32 bits: `mov r32, r32` clears the upper half. */
static inline void back_end_native_zext_w(int dst, int src1)
{
    x86_64_rr_op(0, 0, x86_64_i_mov_m_r, dst, src1);
}

static inline void back_end_native_zext_h(int dst, int src1)
{
    x86_64_rr_op(1, 0, x86_64_i_movzxw, dst, src1);
}

static inline void back_end_native_zext_b(int dst, int src1)
{
    x86_64_rr_op(1, 1, x86_64_i_movzxb, dst, src1);
}

static inline int back_end_jmp_size()
{
    return x86_64_jmp_size;
}

static inline int back_end_branch_size()
{
    return x86_64_test_size + x86_64_jcc_short_size;
}

static inline int back_end_branch_far_size()
{
    return x86_64_test_size + x86_64_jcc_size;
}

static inline void back_end_native_li(int dst, int imm)
{
    x86_64_setreg32s(dst, imm);
}

/* `lea dst, [rip + disp32]` and `mov dst, [rip + disp32]`. The
   displacement is the last 4 bytes of instruction, it is patched
   or relocated later. */
static inline void x86_64_pcrel_op(uint8_t op, int dst)
{
    uint8_t code[7] = {
        x86_64_rex_w | (dst >= x86_64_reg_r8 ? 0x04 : 0x00),
        op,
        (uint8_t) (0x05 | ((dst & 0x7) << 3)),
        0, 0, 0, 0
    };
    back_end_put(code, sizeof (code));
}

/* Address of object, which is placed at the known offset
   from the instruction. */
static inline void back_end_native_lea_pcrel(int dst)
{
    x86_64_pcrel_op(0x8D, dst);
}

/* Address of object, which is read from global offset
   table. Used for objects, which may be defined in other
   module. */
static inline void back_end_native_ld_pcrel(int dst)
{
    x86_64_pcrel_op(0x8B, dst);
}

/* dst += %fs:0. %fs:0 is the thread pointer, offset of thread-local
   object from it is read by back_end_native_ld_pcrel() (initial-exec
   TLS model of System V ABI). */
static inline void back_end_native_add_tp(int dst)
{
    uint8_t code[9] = {
        0x64,
        x86_64_rex_w | (dst >= x86_64_reg_r8 ? 0x04 : 0x00),
        0x03,
        (uint8_t) (0x04 | ((dst & 0x7) << 3)),
        0x25,
        0, 0, 0, 0
    };
    back_end_put(code, sizeof (code));
}

static inline void back_end_native_li64(int dst, int64_t imm)
{
    if (imm >= INT32_MIN && imm <= INT32_MAX)
        x86_64_setreg32s(dst, (int32_t) imm);
    else
        x86_64_setregw(dst, (uintptr_t) imm);
}

static inline int back_end_float_return_reg()
{
    return x86_64_reg_sse_xmm0;
}

static inline int back_end_float_arg_reg(int idx)
{
    return x86_64_reg_sse_xmm0 + idx;
}

/* Single precision load and store, the value is not converted. */
static inline void back_end_native_flw(int fdst, int addr, int off)
{
    x86_64_vex_rm_op(x86_64_vex_pp_f3, x86_64_v_movss_load, fdst, addr, off);
}

static inline void back_end_native_fsw(int src, int addr, int off)
{
    x86_64_vex_rm_op(x86_64_vex_pp_f3, x86_64_v_movss_store, src, addr, off);
}

static inline void back_end_native_fld(int fdst, int addr, int off)
{
    x86_64_vex_rm_op(x86_64_vex_pp_f2, x86_64_v_movss_load, fdst, addr, off);
}

static inline void back_end_native_fsd(int src, int addr, int off)
{
    x86_64_vex_rm_op(x86_64_vex_pp_f2, x86_64_v_movss_store, src, addr, off);
}

static inline void back_end_native_fadd(int fdst, int src1, int src2)
{
    x86_64_fp_op(x86_64_v_addss, fdst, src1, src2);
}

static inline void back_end_native_fsub(int fdst, int src1, int src2)
{
    x86_64_fp_op(x86_64_v_subss, fdst, src1, src2);
}

static inline void back_end_native_fmul(int fdst, int src1, int src2)
{
    x86_64_fp_op(x86_64_v_mulss, fdst, src1, src2);
}

static inline void back_end_native_fdiv(int fdst, int src1, int src2)
{
    x86_64_fp_op(x86_64_v_divss, fdst, src1, src2);
}

static inline void back_end_native_feq(int dst, int src1, int src2)
{
    x86_64_fcmp_eq(1, dst, src1, src2);
}

static inline void back_end_native_flt(int dst, int src1, int src2)
{
    x86_64_fcmp(x86_64_cc_a, dst, src2, src1);
}

static inline void back_end_native_fle(int dst, int src1, int src2)
{
    x86_64_fcmp(x86_64_cc_ae, dst, src2, src1);
}

static inline void back_end_native_fgt(int dst, int src1, int src2)
{
    x86_64_fcmp(x86_64_cc_a, dst, src1, src2);
}

static inline void back_end_native_fge(int dst, int src1, int src2)
{
    x86_64_fcmp(x86_64_cc_ae, dst, src1, src2);
}

static inline void back_end_native_fne(int dst, int src1, int src2)
{
    x86_64_fcmp_eq(0, dst, src1, src2);
}

static inline void back_end_native_fmv_w_x(int fdst, int src)
{
    x86_64_vex_rr_op(x86_64_vex_pp_66, x86_64_vex_map_0f, 0, x86_64_v_movd_x_r, fdst, 0, src);
}

/* 64 bits of integer register to floating point one. */
static inline void back_end_native_fmv_d_x(int fdst, int src)
{
    x86_64_vex_rr_op(x86_64_vex_pp_66, x86_64_vex_map_0f, 1, x86_64_v_movd_x_r, fdst, 0, src);
}

static inline void back_end_native_fmv_x_w(int dst, int src)
{
    x86_64_vex_rr_op(x86_64_vex_pp_66, x86_64_vex_map_0f, 0, x86_64_v_movd_r_x, src, 0, dst);
    x86_64_movsxd(dst, dst);
}

static inline void back_end_native_fmv(int fdst, int src)
{
    if (fdst != src) {
        x86_64_vex_rr_op(x86_64_vex_pp_none, x86_64_vex_map_0f, 0, x86_64_v_movaps, fdst, 0, src);
    }
}

static inline void back_end_native_fzero(int fdst)
{
    x86_64_vex_rr_op(x86_64_vex_pp_none, x86_64_vex_map_0f, 0, x86_64_v_xorps, fdst, fdst, fdst);
}

/* Binary64 constant given by its bits. */
static inline void back_end_native_fli(int fdst, int64_t bits)
{
    if (!bits) {
        back_end_native_fzero(fdst);
        return;
    }
    back_end_native_li64(x86_64_reg_tmp, bits);
    back_end_native_fmv_d_x(fdst, x86_64_reg_tmp);
}

/* Signed 64-bit integer to double. */
static inline void back_end_native_fcvt_d_l(int fdst, int src)
{
    x86_64_vex_rr_op(x86_64_vex_pp_f2, x86_64_vex_map_0f, 1, x86_64_v_cvtsi2ss, fdst, fdst, src);
}

/* Single precision to double precision. */
static inline void back_end_native_fcvt_d_s(int fdst, int src)
{
    x86_64_vex_rr_op(x86_64_vex_pp_f3, x86_64_vex_map_0f, 0, x86_64_v_cvtss2sd, fdst, fdst, src);
}

/* Double precision to single precision. */
static inline void back_end_native_fcvt_s_d(int fdst, int src)
{
    x86_64_vex_rr_op(x86_64_vex_pp_f2, x86_64_vex_map_0f, 0, x86_64_v_cvtss2sd, fdst, fdst, src);
}

/* Variadic function gets number of vector registers with
   arguments in %al. */
static inline void back_end_native_vararg_fregs(int count)
{
    back_end_native_li(x86_64_reg_rax, count);
}

/* Double to signed 64-bit integer, rounded toward zero. */
static inline void back_end_native_fcvt_l_d(int dst, int src)
{
    x86_64_vex_rr_op(x86_64_vex_pp_f2, x86_64_vex_map_0f, 1, x86_64_v_cvttss2si, dst, 0, src);
}

/* Unsigned 64-bit integer to double: high and low halves are
   converted exactly, the sum is rounded once. `ftmp` is
   destroyed. */
static inline void back_end_native_fcvt_d_lu(int fdst, int src, int ftmp)
{
    x86_64_2reg_imm_shift_op(x86_64_i_srl, x86_64_reg_tmp, src, 32);
    back_end_native_fcvt_d_l(fdst, x86_64_reg_tmp);
    back_end_native_li64(x86_64_reg_tmp, 0x41F0000000000000LL); /* 2^32 */
    back_end_native_fmv_d_x(ftmp, x86_64_reg_tmp);
    back_end_native_fmul(fdst, fdst, ftmp);
    x86_64_2reg_imm_shift_op(x86_64_i_sll, x86_64_reg_tmp, src, 32);
    x86_64_imm_shift_op(x86_64_i_srl, x86_64_reg_tmp, 32);
    back_end_native_fcvt_d_l(ftmp, x86_64_reg_tmp);
    back_end_native_fadd(fdst, fdst, ftmp);
}

/* Double to unsigned 64-bit integer. Value below 2^63 is
   converted as is, otherwise conversion gives 1 << 63, and
   the value less 2^63 is added to it. `ftmp` and scratch
   register are destroyed. */
static inline void back_end_native_fcvt_lu_d(int dst, int src, int ftmp)
{
    back_end_native_fcvt_l_d(dst, src);
    back_end_native_li64(x86_64_reg_tmp, 0x43E0000000000000LL); /* 2^63 */
    back_end_native_fmv_d_x(ftmp, x86_64_reg_tmp);
    back_end_native_fsub(ftmp, src, ftmp);
    back_end_native_fcvt_l_d(x86_64_reg_tmp, ftmp);
    x86_64_2reg_imm_shift_op(x86_64_i_sra, x86_64_reg_r11, dst, 63);
    x86_64_2reg_op(x86_64_i_and, x86_64_reg_tmp, x86_64_reg_r11);
    x86_64_2reg_op(x86_64_i_or, dst, x86_64_reg_tmp);
}

static inline void back_end_native_lb(int dst, int addr, int off)
{
    x86_64_rm_op(1, 0, x86_64_i_movsxb, dst, addr, off);
}

static inline void back_end_native_lbu(int dst, int addr, int off)
{
    x86_64_rm_op(0, 0, x86_64_i_movzxb, dst, addr, off);
}

static inline void back_end_native_lh(int dst, int addr, int off)
{
    x86_64_rm_op(1, 0, x86_64_i_movsxw, dst, addr, off);
}

static inline void back_end_native_lhu(int dst, int addr, int off)
{
    x86_64_rm_op(0, 0, x86_64_i_movzxw, dst, addr, off);
}

static inline void back_end_native_lw(int dst, int addr, int off)
{
    x86_64_rm_op(1, 0, x86_64_i_movsxd, dst, addr, off);
}

static inline void back_end_native_lwu(int dst, int addr, int off)
{
    x86_64_rm_op(0, 0, x86_64_i_mov_m_r, dst, addr, off);
}

static inline void back_end_native_ld(int dst, int addr, int off)
{
    x86_64_rm_op(1, 0, x86_64_i_mov_m_r, dst, addr, off);
}

static inline void back_end_native_sb(int src, int addr, int off)
{
    x86_64_rm_op(0, 1, x86_64_i_mov_r_m_b, src, addr, off);
}

static inline void back_end_native_sh(int src, int addr, int off)
{
    x86_64_put_byte(x86_64_prefix_16);
    x86_64_rm_op(0, 0, x86_64_i_mov_r_m, src, addr, off);
}

static inline void back_end_native_sw(int src, int addr, int off)
{
    x86_64_rm_op(0, 0, x86_64_i_mov_r_m, src, addr, off);
}

static inline void back_end_native_sd(int src, int addr, int off)
{
    x86_64_rm_op(1, 0, x86_64_i_mov_r_m, src, addr, off);
}

static inline void back_end_native_store_imm(int imm, int addr, int off, int bytes)
{
    switch (bytes) {
    case 1:
        x86_64_rm_op(0, 0, x86_64_i_mov_m_imm_b, 0, addr, off);
        x86_64_put_byte(imm & 0xFF);
        break;
    case 2:
        x86_64_put_byte(x86_64_prefix_16);
        x86_64_rm_op(0, 0, x86_64_i_mov_m_imm, 0, addr, off);
        x86_64_put_imm16(imm);
        break;
    case 4:
        x86_64_rm_op(0, 0, x86_64_i_mov_m_imm, 0, addr, off);
        x86_64_put_imm32(imm);
        break;
    default:
        x86_64_rm_op(1, 0, x86_64_i_mov_m_imm, 0, addr, off);
        x86_64_put_imm32(imm);
        break;
    }
}

static inline void back_end_native_ret()
{
    x86_64_ret();
}

static inline void back_end_native_call(int off)
{
    x86_64_rel32_op(x86_64_i_call, off);
}

static inline void back_end_native_call_reg(int reg)
{
    x86_64_rr_op(0, 0, x86_64_i_call_rm, x86_64_i_call_rm_ext, reg);
}

static inline void back_end_native_jmp(int off)
{
    x86_64_rel32_op(x86_64_i_jmp, off);
}

static inline void back_end_native_beq(int src1, int src2, int off)
{
    x86_64_2reg_op(x86_64_i_cmp, src1, src2);
    x86_64_rel32_op(x86_64_i_jcc | x86_64_cc_e, off - x86_64_cmp_size);
}

static inline void back_end_native_bne(int src1, int src2, int off)
{
    x86_64_2reg_op(x86_64_i_cmp, src1, src2);
    x86_64_rel32_op(x86_64_i_jcc | x86_64_cc_ne, off - x86_64_cmp_size);
}

static inline void back_end_native_beqz(int reg, int off)
{
    x86_64_branch(x86_64_cc_e, reg, off);
}

static inline void back_end_native_bnez(int reg, int off)
{
    x86_64_branch(x86_64_cc_ne, reg, off);
}

static inline void back_end_native_beqz_far(int reg, int off)
{
    x86_64_branch_far(x86_64_cc_e, reg, off);
}

static inline void back_end_native_bnez_far(int reg, int off)
{
    x86_64_branch_far(x86_64_cc_ne, reg, off);
}

static inline bool back_end_native_imm_fits(unused int imm)
{
    return 1;
}

static inline void back_end_native_ecall()
{
    x86_64_put_op(x86_64_i_syscall);
}

static inline void back_end_native_jmp_reg(int reg)
{
    x86_64_rr_op(0, 0, x86_64_i_jmp_reg, x86_64_i_jmp_reg_ext, reg);
}

static inline void back_end_native_syscall_0(int syscall)
{
    back_end_native_li(x86_64_reg_rax, syscall);
    back_end_native_ecall();
}

static inline void back_end_native_syscall_1(int syscall, int _1)
{
    back_end_native_li(x86_64_reg_rdi, _1);
    back_end_native_syscall_0(syscall);
}

static inline void back_end_native_syscall_2(int syscall, int _1, int _2)
{
    back_end_native_li(x86_64_reg_rsi, _2);
    back_end_native_syscall_1(syscall, _1);
}

static inline void back_end_native_syscall_3(int syscall, int _1, int _2, int _3)
{
    back_end_native_li(x86_64_reg_rdx, _3);
    back_end_native_syscall_2(syscall, _1, _2);
}

static inline void back_end_native_syscall_4(int syscall, int _1, int _2, int _3, int _4)
{
    back_end_native_li(x86_64_reg_r10, _4);
    back_end_native_syscall_3(syscall, _1, _2, _3);
}

static inline void back_end_native_syscall_5(int syscall, int _1, int _2, int _3, int _4, int _5)
{
    back_end_native_li(x86_64_reg_r8, _5);
    back_end_native_syscall_4(syscall, _1, _2, _3, _4);
}

static inline void back_end_native_syscall_6(int syscall, int _1, int _2, int _3, int _4, int _5, int _6)
{
    back_end_native_li(x86_64_reg_r9, _6);
    back_end_native_syscall_5(syscall, _1, _2, _3, _4, _5);
}

static inline int back_end_align_to_16_bytes(int num)
{
    return (num + 15) & ~15;
}

static inline int back_end_native_frame_size(int usage, bool has_call)
{
    if (!usage && !has_call) {
        return 0;
    }
    return back_end_align_to_16_bytes(usage + 8) - 8;
}

static inline void back_end_native_prologue(int frame, unused bool has_call)
{
    if (frame) {
        back_end_native_addi(x86_64_reg_rsp, x86_64_reg_rsp, -frame);
    }
}

static inline void back_end_native_epilogue(int frame, unused bool has_call)
{
    if (frame) {
        back_end_native_addi(x86_64_reg_rsp, x86_64_reg_rsp, frame);
    }
}

/**********************************************
 **               Entry stub                 **
 **********************************************/

static inline void back_end_native_start(uint64_t main_off)
{
    back_end_native_addi(x86_64_reg_rsp, x86_64_reg_rsp, -16);
    back_end_native_call((int) (main_off - back_end_seek()));
    back_end_native_sw(back_end_return_reg(), x86_64_reg_rsp, 0);

    back_end_native_li(x86_64_reg_rdi, 1);
    back_end_native_mv(x86_64_reg_rsi, x86_64_reg_rsp);
    back_end_native_li(x86_64_reg_rdx, 4);
    back_end_native_syscall_0(x86_64_sys_write);

    back_end_native_syscall_1(x86_64_sys_exit, 0);
}

#endif // WEAK_COMPILER_BACKEND_X86_64_H
