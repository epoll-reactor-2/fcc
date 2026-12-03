/* risc_v.h - RISC-V instructions and registers.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_RISC_V_H
#define WEAK_COMPILER_BACKEND_RISC_V_H

#include "util/compiler.h"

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

#define risc_v_F_flw                (0b0000111 + (2 << 12))
#define risc_v_F_fsw                (0b0100111 + (2 << 12))
#define risc_v_F_fadd_s             (0b1010011 + (0x00u << 25))
#define risc_v_F_fsub_s             (0b1010011 + (0x04u << 25))
#define risc_v_F_fmul_s             (0b1010011 + (0x08u << 25))
#define risc_v_F_fdiv_s             (0b1010011 + (0x0Cu << 25))
#define risc_v_F_fsgnj_s            (0b1010011 + (0x10u << 25) + (0 << 12))
#define risc_v_F_fle_s              (0b1010011 + (0x50u << 25) + (0 << 12))
#define risc_v_F_flt_s              (0b1010011 + (0x50u << 25) + (1 << 12))
#define risc_v_F_feq_s              (0b1010011 + (0x50u << 25) + (2 << 12))
#define risc_v_F_fcvt_w_s           (0b1010011 + (0x60u << 25) + (1 << 12))
#define risc_v_F_fcvt_s_w           (0b1010011 + (0x68u << 25) + (0 << 12))
#define risc_v_F_fmv_x_w            (0b1010011 + (0x70u << 25) + (0 << 12))
#define risc_v_F_fmv_w_x            (0b1010011 + (0x78u << 25) + (0 << 12))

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

#define back_end_reg_pool_size      __weak_array_size(back_end_reg_pool)
#define back_end_freg_pool_size     __weak_array_size(back_end_freg_pool)

/* Scratch integer register, used to materialize floating point
   immediates. Never holds a value across instructions. */
#define back_end_reg_scratch    risc_v_reg_t0
#define back_end_reg_sp         risc_v_reg_sp

/* Size of a stack slot preserving one pool register. */
#define back_end_reg_save_bytes     8
#define back_end_freg_save_bytes    4

#define back_end_max_call_args  8
#define back_end_max_symbols    4096
#define back_end_max_instrs     8192

/* `_start` is a fixed size stub generated twice: once to reserve
   the space (`main` offset is not known yet) and once more at the
   very end, when every function is laid out. */
#define back_end_start_size     (11 * 4)

#endif // WEAK_COMPILER_BACKEND_RISC_V_H
