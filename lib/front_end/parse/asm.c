/* asm.c - GNU asm statements with operands.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "front_end/parse/asm.h"
#include "util/alloc.h"
#include <ctype.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* General purpose registers of x86-64 by their sizes. */
struct asm_reg {
    const char *n64;
    const char *n32;
    const char *n16;
    const char *n8;
    /** High byte, or NULL. */
    const char *h8;
};

enum {
    REG_RAX, REG_RBX, REG_RCX, REG_RDX, REG_RSI, REG_RDI,
    REG_R8,  REG_R9,  REG_R10, REG_R11, REG_R12, REG_R13,
    REG_R14, REG_R15, REG_RBP, REG_RSP, REG_COUNT, REG_NONE = -1
};

static const struct asm_reg regs[REG_COUNT] = {
    { "rax", "eax",  "ax",   "al",   "ah" },
    { "rbx", "ebx",  "bx",   "bl",   "bh" },
    { "rcx", "ecx",  "cx",   "cl",   "ch" },
    { "rdx", "edx",  "dx",   "dl",   "dh" },
    { "rsi", "esi",  "si",   "sil",  NULL },
    { "rdi", "edi",  "di",   "dil",  NULL },
    { "r8",  "r8d",  "r8w",  "r8b",  NULL },
    { "r9",  "r9d",  "r9w",  "r9b",  NULL },
    { "r10", "r10d", "r10w", "r10b", NULL },
    { "r11", "r11d", "r11w", "r11b", NULL },
    { "r12", "r12d", "r12w", "r12b", NULL },
    { "r13", "r13d", "r13w", "r13b", NULL },
    { "r14", "r14d", "r14w", "r14b", NULL },
    { "r15", "r15d", "r15w", "r15b", NULL },
    { "rbp", "ebp",  "bp",   "bpl",  NULL },
    { "rsp", "esp",  "sp",   "spl",  NULL },
};

/* Registers for `r` constraint, in order of choice. %r11 keeps
   address of slots, %rbp and %rsp are frame. */
static const int pool[] = {
    REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RDI, REG_R8, REG_R9,
    REG_R10, REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15
};

/* Registers for `q` constraint: ones with byte registers in
   any mode. */
static const int pool_q[] = { REG_RAX, REG_RBX, REG_RCX, REG_RDX };

/* Registers %xmm0-%xmm15, none is kept by calls. */
#define SSE_REG_COUNT 16

static char    *text;
static uint64_t text_len;
static uint64_t text_cap;

static void emit_str(const char *s)
{
    uint64_t n = strlen(s);

    if (text_len + n + 1 > text_cap) {
        text_cap = (text_len + n + 1) * 2;
        text = weak_realloc(text, text_cap);
    }
    memcpy(text + text_len, s, n);
    text_len += n;
    text[text_len] = '\0';
}

static void emit(const char *fmt, ...)
{
    va_list args;
    char    buf[1024];

    va_start(args, fmt);
    vsnprintf(buf, sizeof (buf), fmt, args);
    va_end(args);

    emit_str(buf);
}

const char *asm_thunks_text()
{
    return text ? text : "";
}

/* Registers of 1, 2, 4 and 8 bytes. */
static const char *atomic_rax[] = { "al",  "ax", "eax", "rax" };
static const char *atomic_rcx[] = { "cl",  "cx", "ecx", "rcx" };
static const char *atomic_rdx[] = { "dl",  "dx", "edx", "rdx" };
static const char *atomic_rsi[] = { "sil", "si", "esi", "rsi" };

/* Operations, which are loops of `cmpxchg`. Old value is in %rax,
   operand is in %rsi, new value is computed in %rcx. */
struct atomic_op {
    const char *name;
    const char *insn;
    bool        nand;
};

static const struct atomic_op atomic_ops[] = {
    { "add",  "add", 0 },
    { "sub",  "sub", 0 },
    { "and",  "and", 0 },
    { "or",   "or",  0 },
    { "xor",  "xor", 0 },
    { "nand", "and", 1 }
};

/* Return of value in %rax, narrow one is extended. */
static void emit_atomic_ret(uint32_t k)
{
    if (k == 0) {
        emit("\tmovzbl %%al, %%eax\n");
    }
    if (k == 1) {
        emit("\tmovzwl %%ax, %%eax\n");
    }
    emit("\tret\n");
}

/* Body of `op` with operands of 1 << k bytes. All operations are
   sequentially consistent, whatever order is asked for. */
static bool emit_atomic_body(const char *op, uint32_t k)
{
    char s = "bwlq"[k];

    if (!strcmp(op, "load")) {
        emit("\tmov%c (%%rdi), %%%s\n", s, atomic_rax[k]);
        emit_atomic_ret(k);
        return 1;
    }
    if (!strcmp(op, "store")) {
        emit("\txchg%c %%%s, (%%rdi)\n\tret\n", s, atomic_rsi[k]);
        return 1;
    }
    if (!strcmp(op, "exchange")) {
        emit("\txchg%c %%%s, (%%rdi)\n\tmovq %%rsi, %%rax\n", s, atomic_rsi[k]);
        emit_atomic_ret(k);
        return 1;
    }
    if (!strcmp(op, "compare_exchange")) {
        /* (object, expected, desired, ...). */
        emit("\tmov%c (%%rsi), %%%s\n", s, atomic_rax[k]);
        emit("\tlock cmpxchg%c %%%s, (%%rdi)\n", s, atomic_rdx[k]);
        emit("\tsete %%cl\n\tje 1f\n");
        emit("\tmov%c %%%s, (%%rsi)\n", s, atomic_rax[k]);
        emit("1:\n\tmovzbl %%cl, %%eax\n\tret\n");
        return 1;
    }

    for (uint32_t i = 0; i < sizeof (atomic_ops) / sizeof (*atomic_ops); ++i) {
        const struct atomic_op *o = &atomic_ops[i];
        char fetch_op[32];
        char op_fetch[32];

        snprintf(fetch_op, sizeof (fetch_op), "fetch_%s", o->name);
        snprintf(op_fetch, sizeof (op_fetch), "%s_fetch", o->name);
        if (strcmp(op, fetch_op) && strcmp(op, op_fetch)) {
            continue;
        }

        emit("\tmov%c (%%rdi), %%%s\n1:\n", s, atomic_rax[k]);
        emit("\tmovq %%rax, %%rcx\n");
        emit("\t%s%c %%%s, %%%s\n", o->insn, s, atomic_rsi[k], atomic_rcx[k]);
        if (o->nand) {
            emit("\tnot%c %%%s\n", s, atomic_rcx[k]);
        }
        emit("\tlock cmpxchg%c %%%s, (%%rdi)\n\tjne 1b\n", s, atomic_rcx[k]);
        if (!strcmp(op, op_fetch)) {
            emit("\tmovq %%rcx, %%rax\n");
        }
        emit_atomic_ret(k);
        return 1;
    }
    return 0;
}

/* Intrinsics. Vectors are passed and returned by address, as any
   structure: result is stored to (%rdi), operands are in (%rsi)
   and (%rdx). Temporaries are not aligned to 16 bytes. */
struct intrinsic {
    const char *name;
    const char *body;
};

#define INTRINSIC_RET "\tmovdqu %xmm0, (%rdi)\n\tmovq %rdi, %rax\n\tret\n"

static const struct intrinsic intrinsics[] = {
    { "atomic_thread_fence",   "\tmfence\n\tret\n" },
    { "atomic_signal_fence",   "\tret\n" },
    { "_mm_mfence",            "\tmfence\n\tret\n" },
    { "_mm_setzero_si128",     "\tpxor %xmm0, %xmm0\n" INTRINSIC_RET },
    { "_mm_set1_epi32",        "\tmovd %esi, %xmm0\n\tpshufd $0, %xmm0, %xmm0\n" INTRINSIC_RET },
    { "_mm_load_si128",        "\tmovdqu (%rsi), %xmm0\n" INTRINSIC_RET },
    { "_mm_stream_load_si128", "\tmovntdqa (%rsi), %xmm0\n" INTRINSIC_RET },
    { "_mm_store_si128",       "\tmovdqu (%rsi), %xmm0\n\tmovdqu %xmm0, (%rdi)\n\tret\n" },
    { "_mm_max_epu32",         "\tmovdqu (%rsi), %xmm0\n\tmovdqu (%rdx), %xmm1\n\tpmaxud %xmm1, %xmm0\n" INTRINSIC_RET },
    { "_mm_min_epu32",         "\tmovdqu (%rsi), %xmm0\n\tmovdqu (%rdx), %xmm1\n\tpminud %xmm1, %xmm0\n" INTRINSIC_RET }
};

/* Body of __atomic_<op>_<size>. */
static bool emit_atomic(const char *name)
{
    static const char prefix[] = "__atomic_";
    size_t            head     = sizeof (prefix) - 1;
    size_t            len      = strlen(name);
    char              op[64]   = {0};

    if (strncmp(name, prefix, head) || len < head + 3 || len >= sizeof (op) || name[len - 2] != '_') {
        return 0;
    }
    memcpy(op, name + head, len - 2 - head);

    switch (name[len - 1]) {
    case '1': return emit_atomic_body(op, 0);
    case '2': return emit_atomic_body(op, 1);
    case '4': return emit_atomic_body(op, 2);
    case '8': return emit_atomic_body(op, 3);
    default:  return 0;
    }
}

static bool emit_intrinsic(const char *name)
{
    for (uint32_t i = 0; i < sizeof (intrinsics) / sizeof (*intrinsics); ++i) {
        if (!strcmp(name, intrinsics[i].name)) {
            emit("%s", intrinsics[i].body);
            return 1;
        }
    }
    return 0;
}

void asm_helper_add(const char *name)
{
    char type[192] = {0};

    snprintf(type, sizeof (type), "\t.type %s, @function\n", name);
    if (strstr(asm_thunks_text(), type)) {
        return;
    }

    uint64_t start = text_len;

    /* One copy is kept by linker. */
    emit("\t.section .text.%s,\"axG\",@progbits,%s,comdat\n", name, name);
    emit("\t.weak %s\n\t.hidden %s\n%s\t.p2align 4\n%s:\n", name, name, type, name);

    if (!emit_intrinsic(name) && !emit_atomic(name)) {
        text_len = start;
        if (text) {
            text[start] = '\0';
        }
        return;
    }
    emit("\t.size %s, .-%s\n", name, name);
    emit("\t.section .note.GNU-stack,\"\",@progbits\n");
}

/* Labels of file scope assembly, see asm_file_labels(). */
static char    *labels;
static uint64_t labels_len;

const char *asm_file_labels()
{
    return labels ? labels : "";
}

static bool is_label_char(char c)
{
    return isalnum((unsigned char) c) || c == '_' || c == '.' || c == '$';
}

/* Whether `name` is declared by .globl or .global in `source`. */
static bool is_declared_global(const char *source, const char *name, uint64_t len)
{
    const char *p = source;

    while ((p = strstr(p, ".glob"))) {
        while (is_label_char(*p)) { ++p; }
        while (*p == ' ' || *p == '\t') { ++p; }
        if (!strncmp(p, name, len) && !is_label_char(p[len])) {
            return 1;
        }
    }
    return 0;
}

static void label_add(const char *name, uint64_t len)
{
    labels = weak_realloc(labels, labels_len + len + 2);
    if (labels_len > 0) {
        labels[labels_len++] = ',';
    }
    memcpy(labels + labels_len, name, len);
    labels_len += len;
    labels[labels_len] = '\0';
}

void asm_file_add(const char *source)
{
    emit_str("\t.text\n");
    emit_str(source);
    emit_str("\n\t.section .note.GNU-stack,\"\",@progbits\n");

    /* Statement may start with `label:`. */
    for (const char *p = source; *p; ) {
        while (isspace((unsigned char) *p) || *p == ';') { ++p; }

        const char *name = p;
        while (is_label_char(*p)) { ++p; }

        if (*p == ':' && p > name) {
            uint64_t len = (uint64_t) (p - name);
            if (!isdigit((unsigned char) *name) && strncmp(name, ".L", 2) && !is_declared_global(source, name, len)) {
                label_add(name, len);
            }
            ++p;
            continue;
        }
        while (*p && *p != '\n' && *p != ';') { ++p; }
    }
}

void asm_thunks_reset()
{
    if (labels) {
        weak_free(labels);
    }
    labels = NULL;
    labels_len = 0;
    if (text) {
        weak_free(text);
    }
    text = NULL;
    text_len = 0;
    text_cap = 0;
}

/* Constraint without modifiers =, +, &, %. */
static const char *constraint_letters(const char *c)
{
    while (*c == '=' || *c == '+' || *c == '&' || *c == '%') {
        ++c;
    }
    return c;
}

static int specific_reg(char c)
{
    switch (c) {
    case 'a': return REG_RAX;
    case 'b': return REG_RBX;
    case 'c': return REG_RCX;
    case 'd': return REG_RDX;
    case 'S': return REG_RSI;
    case 'D': return REG_RDI;
    default:  return REG_NONE;
    }
}

static bool is_reg_letter(char c)
{
    return specific_reg(c) != REG_NONE || c == 'r' || c == 'q' ||
           c == 'R' || c == 'Q' || c == 'g' || (c >= '0' && c <= '9');
}

static bool is_imm_letter(char c)
{
    return strchr("inIJKLMNeEFsXZ", c) != NULL;
}

/* Condition of flag output operand `=@cc<cond>`, or NULL. */
static const char *flag_output(const char *constraint)
{
    const char *c = constraint_letters(constraint);
    return !strncmp(c, "@cc", 3) ? c + 3 : NULL;
}

enum asm_operand_kind asm_operand_kind(const char *constraint, bool is_const)
{
    if (flag_output(constraint)) {
        return ASM_OPERAND_FLAG;
    }

    const char *c = constraint_letters(constraint);
    bool        reg = 0;
    bool        mem = 0;
    bool        imm = 0;
    bool        sse = 0;

    for (; *c; ++c) {
        sse |= *c == 'x' || *c == 'v';
        reg |= is_reg_letter(*c);
        mem |= *c == 'm' || *c == 'o' || *c == 'V';
        imm |= is_imm_letter(*c);
    }

    if (imm && is_const && !reg) {
        return ASM_OPERAND_IMM;
    }
    if (reg) {
        return ASM_OPERAND_REG;
    }
    if (mem) {
        return ASM_OPERAND_MEM;
    }
    if (sse) {
        return ASM_OPERAND_SSE;
    }
    if (imm && is_const) {
        return ASM_OPERAND_IMM;
    }
    return ASM_OPERAND_REG;
}

enum asm_operand_kind asm_operand_kind_at(const struct asm_operand *ops, uint64_t i, bool is_const)
{
    const char *c = constraint_letters(ops[i].constraint);

    /* Outputs go before inputs. */
    if (!ops[i].output && *c >= '0' && *c <= '9') {
        uint64_t m = (uint64_t) (*c - '0');
        if (m < i && ops[m].output && asm_operand_kind(ops[m].constraint, 0) == ASM_OPERAND_SSE) {
            return ASM_OPERAND_SSE;
        }
    }
    return asm_operand_kind(ops[i].constraint, is_const);
}

/* Register of clobber name, like "rax", "eax", "%al", or REG_NONE. */
static int clobber_reg(const char *name)
{
    if (*name == '%') {
        ++name;
    }
    for (int i = 0; i < REG_COUNT; ++i) {
        const struct asm_reg *r = &regs[i];
        if (!strcmp(name, r->n64) || !strcmp(name, r->n32) ||
            !strcmp(name, r->n16) || !strcmp(name, r->n8) ||
            (r->h8 && !strcmp(name, r->h8))) {
            return i;
        }
    }
    return REG_NONE;
}

/* Number of register of clobber name, like "xmm0" or "%ymm1", or
   REG_NONE. */
static int clobber_sse_reg(const char *name)
{
    if (*name == '%') {
        ++name;
    }
    if (strncmp(name, "xmm", 3) && strncmp(name, "ymm", 3) && strncmp(name, "zmm", 3)) {
        return REG_NONE;
    }
    int reg = atoi(name + 3);
    return reg < SSE_REG_COUNT ? reg : REG_NONE;
}

/* Value of `size` bytes between SSE register and memory at `mem`. */
static void emit_sse_move(int reg, uint64_t size, const char *mem, bool store)
{
    const char *insn = size == 4 ? "movss" : size <= 8 ? "movq" : size == 16 ? "movups" : "vmovups";
    char        name[16];

    snprintf(name, sizeof (name), "%%%cmm%d", size <= 16 ? 'x' : size == 32 ? 'y' : 'z', reg);
    if (store) {
        emit("\t%s %s, %s\n", insn, name, mem);
    } else {
        emit("\t%s %s, %s\n", insn, mem, name);
    }
}

static const char *reg_name(int reg, uint64_t size)
{
    switch (size) {
    case 1:  return regs[reg].n8;
    case 2:  return regs[reg].n16;
    case 4:  return regs[reg].n32;
    default: return regs[reg].n64;
    }
}

static char size_suffix(uint64_t size)
{
    switch (size) {
    case 1:  return 'b';
    case 2:  return 'w';
    case 4:  return 'l';
    default: return 'q';
    }
}

/* Operand of statement with its location in the function. */
struct thunk_op {
    struct asm_operand   *op;
    enum asm_operand_kind kind;
    /** Register of value, or base register of memory operand.
        Number of SSE register for ASM_OPERAND_SSE. */
    int                   reg;
    bool                  rw;
};

static int pick(const int *candidates, size_t count, bool *used)
{
    for (size_t i = 0; i < count; ++i) {
        if (!used[candidates[i]]) {
            return candidates[i];
        }
    }
    return REG_NONE;
}

static bool fail(char *err, size_t err_size, const char *fmt, const char *arg)
{
    snprintf(err, err_size, fmt, arg);
    return 0;
}

static bool emit_template(
    const char      *templ,
    struct thunk_op *ops,
    uint64_t         count,
    const char     **labels,
    uint64_t         labels_count,
    unsigned         uid,
    char            *err,
    size_t           err_size
) {
#define PUT(s_) emit_str(s_)

    emit_str("\t");
    for (const char *c = templ; *c; ++c) {
        if (*c != '%') {
            char s[2] = { *c, '\0' };
            PUT(s);
            continue;
        }

        ++c;
        if (*c == '%') { PUT("%"); continue; }
        if (*c == '=') { char u[32]; snprintf(u, sizeof (u), "%u", uid); PUT(u); continue; }

        char mod = 0;
        if (strchr("kqwbhcnaPxtg", *c) && (c[1] == '[' || (c[1] >= '0' && c[1] <= '9'))) {
            mod = *c++;
        }
        /* `{`, `|` and `}` separate assembler dialects. */
        if (*c == '{' || *c == '|' || *c == '}') {
            char s[2] = { *c, '\0' };
            PUT(s);
            continue;
        }
        if (*c == 'l' && (c[1] == '[' || (c[1] >= '0' && c[1] <= '9'))) {
            uint64_t label = labels_count;
            char     s[64];

            if (c[1] == '[') {
                const char *end = strchr(c, ']');
                size_t      len = end ? (size_t) (end - c - 2) : 0;
                for (uint64_t i = 0; end && i < labels_count; ++i) {
                    if (strlen(labels[i]) == len && !strncmp(labels[i], c + 2, len)) {
                        label = i;
                    }
                }
                c = end ? end : c + 1;
            } else {
                /* Labels are numbered after operands, `+` operand is
                   both output and input. */
                uint64_t num   = strtoull(c + 1, (char **) &c, 10);
                uint64_t first = count;
                --c;
                for (uint64_t i = 0; i < count; ++i) {
                    first += ops[i].rw;
                }
                label = num >= first ? num - first : labels_count;
            }
            if (label >= labels_count) {
                return fail(err, err_size, "%s", "Unknown label in inline assembly");
            }
            snprintf(s, sizeof (s), ".Lfcc_goto%u_%llu", uid, (unsigned long long) label);
            PUT(s);
            continue;
        }

        int idx = -1;
        if (*c == '[') {
            const char *end = strchr(c, ']');
            if (!end) {
                return fail(err, err_size, "%s", "Unterminated operand name in inline assembly");
            }
            for (uint64_t i = 0; i < count; ++i) {
                if (strlen(ops[i].op->name) == (size_t) (end - c - 1) &&
                    !strncmp(ops[i].op->name, c + 1, (size_t) (end - c - 1))) {
                    idx = (int) i;
                }
            }
            if (idx < 0) {
                return fail(err, err_size, "%s", "Unknown operand name in inline assembly");
            }
            c = end;
        } else if (*c >= '0' && *c <= '9') {
            idx = *c - '0';
            if (c[1] >= '0' && c[1] <= '9') {
                idx = idx * 10 + (*++c - '0');
            }
        } else {
            char what[2] = { *c, '\0' };
            return fail(err, err_size, "Unknown `%%%s` in inline assembly", what);
        }

        if ((uint64_t) idx >= count)
            return fail(err, err_size, "%s", "Operand number out of range in inline assembly");

        struct thunk_op *o = &ops[idx];
        char             s[64];

        switch (o->kind) {
        case ASM_OPERAND_FLAG:
            return fail(err, err_size, "Flag output `%s` is used in inline assembly", o->op->constraint);
        case ASM_OPERAND_IMM:
            if (mod == 'c' || mod == 'P') {
                snprintf(s, sizeof (s), "%lld", (long long) o->op->imm);
            } else if (mod == 'n') {
                snprintf(s, sizeof (s), "%lld", -(long long) o->op->imm);
            } else {
                snprintf(s, sizeof (s), "$%lld", (long long) o->op->imm);
            }
            break;
        case ASM_OPERAND_MEM:
            snprintf(s, sizeof (s), "(%%%s)", regs[o->reg].n64);
            break;
        case ASM_OPERAND_SSE: {
            char kind = o->op->size <= 16 ? 'x' : o->op->size == 32 ? 'y' : 'z';
            if (mod == 'x') { kind = 'x'; }
            if (mod == 't') { kind = 'y'; }
            if (mod == 'g') { kind = 'z'; }
            snprintf(s, sizeof (s), "%%%cmm%d", kind, o->reg);
            break;
        }
        case ASM_OPERAND_REG: {
            uint64_t size = o->op->size;
            if (mod == 'k') { size = 4; }
            if (mod == 'q') { size = 8; }
            if (mod == 'w') { size = 2; }
            if (mod == 'b') { size = 1; }
            if (mod == 'h') {
                if (!regs[o->reg].h8) {
                    return fail(err, err_size, "%s", "No high byte register for `%h` operand");
                }
                snprintf(s, sizeof (s), "%%%s", regs[o->reg].h8);
            } else if (mod == 'a') {
                snprintf(s, sizeof (s), "(%%%s)", regs[o->reg].n64);
            } else {
                snprintf(s, sizeof (s), "%%%s", reg_name(o->reg, size));
            }
            break;
        }
        }
        PUT(s);
    }

    PUT("\n");
#undef PUT
    return 1;
}

/* Whether value of operand is stored after the template. */
static bool has_value(const struct thunk_op *t)
{
    return t->op->output && (t->kind == ASM_OPERAND_REG || t->kind == ASM_OPERAND_FLAG);
}

/* Registers of output operands to the frame of function. */
static void emit_save_outputs(const struct thunk_op *t, uint64_t count)
{
    uint64_t k = 0;
    for (uint64_t i = 0; i < count; ++i) {
        if (!has_value(&t[i])) {
            continue;
        }
        if (t[i].kind == ASM_OPERAND_REG) {
            emit("\tmovq %%%s, %llu(%%rsp)\n", regs[t[i].reg].n64, (unsigned long long) (8 + (k * 8)));
        }
        ++k;
    }
}

bool asm_thunk_add(
    const char         *name,
    const char         *templ,
    struct asm_operand *ops,
    uint64_t            count,
    const char         *clobbers,
    const char        **labels,
    uint64_t            labels_count,
    char               *err,
    size_t              err_size
) {
    static unsigned  uid = 0;
    bool             used[REG_COUNT] = {0};
    bool             used_sse[SSE_REG_COUNT] = {0};
    struct thunk_op *t = weak_calloc(count + 1, sizeof (struct thunk_op));
    uint64_t         outs = 0;
    uint64_t         start = text_len;
    bool             ok = 0;

    used[REG_R11] = 1;
    used[REG_RSP] = 1;
    used[REG_RBP] = 1;

    /* Clobbered registers keep no operands. */
    for (const char *c = clobbers; c && *c; ) {
        const char *end = strchr(c, ',');
        char        reg[32] = {0};
        size_t      len = end ? (size_t) (end - c) : strlen(c);
        if (len < sizeof (reg)) {
            memcpy(reg, c, len);
            int r = clobber_reg(reg);
            if (r != REG_NONE) {
                used[r] = 1;
            }
            r = clobber_sse_reg(reg);
            if (r != REG_NONE) {
                used_sse[r] = 1;
            }
        }
        c = end ? end + 1 : c + len;
    }

    for (uint64_t i = 0; i < count; ++i) {
        t[i].op   = &ops[i];
        t[i].reg  = REG_NONE;
        t[i].rw   = strchr(ops[i].constraint, '+') != NULL;
        t[i].kind = ops[i].output
            ? asm_operand_kind(ops[i].constraint, 0)
            : asm_operand_kind_at(ops, i, 1);
        if (!ops[i].output && t[i].kind == ASM_OPERAND_IMM) {
            continue;
        }
        if (ops[i].output && t[i].kind == ASM_OPERAND_IMM) {
            fail(err, err_size, "Output operand `%s` cannot be immediate", ops[i].constraint);
            goto out;
        }
        if (t[i].kind == ASM_OPERAND_SSE && (ops[i].size > 64 || (ops[i].output && ops[i].size < 4))) {
            fail(err, err_size, "Unsupported size of operand of constraint `%s`", ops[i].constraint);
            goto out;
        }
        /* Input operands, which are passed as immediate by parser,
           are already decided by asm_operand_kind(). */
    }

    /* 1. Specific registers, they cannot be given to others. Input
          may share register with output, which is not early clobber
          (`&`), as `"=a" (x) : "a" (y)` of cpuid. */
    {
        bool in_regs[REG_COUNT]  = {0};
        bool out_regs[REG_COUNT] = {0};
        bool early[REG_COUNT]    = {0};

        for (uint64_t i = 0; i < count; ++i) {
            if (t[i].kind != ASM_OPERAND_REG) {
                continue;
            }
            for (const char *c = constraint_letters(ops[i].constraint); *c; ++c) {
                int r = specific_reg(*c);
                if (r == REG_NONE) {
                    continue;
                }

                bool clash = ops[i].output
                    ? out_regs[r] || (in_regs[r] && strchr(ops[i].constraint, '&'))
                    : in_regs[r] || early[r];
                if (clash || (used[r] && !in_regs[r] && !out_regs[r])) {
                    fail(err, err_size, "Register of constraint `%s` is used twice", ops[i].constraint);
                    goto out;
                }

                if (ops[i].output) {
                    out_regs[r] = 1;
                    early[r] = strchr(ops[i].constraint, '&') != NULL;
                } else {
                    in_regs[r] = 1;
                }
                used[r] = 1;
                t[i].reg = r;
                break;
            }
        }
    }

    /* 2. Any register, or base register of memory operand. */
    for (uint64_t i = 0; i < count; ++i) {
        const char *c = constraint_letters(ops[i].constraint);

        if (t[i].kind == ASM_OPERAND_IMM || t[i].kind == ASM_OPERAND_FLAG || t[i].reg != REG_NONE) {
            continue;
        }
        /* Matching constraint is assigned below. */
        if ((t[i].kind == ASM_OPERAND_REG || t[i].kind == ASM_OPERAND_SSE) && *c >= '0' && *c <= '9') {
            continue;
        }

        if (t[i].kind == ASM_OPERAND_SSE) {
            for (int x = 0; x < SSE_REG_COUNT && t[i].reg == REG_NONE; ++x) {
                if (!used_sse[x]) {
                    used_sse[x] = 1;
                    t[i].reg = x;
                }
            }
            if (t[i].reg == REG_NONE) {
                fail(err, err_size, "No register is left for constraint `%s`", ops[i].constraint);
                goto out;
            }
            continue;
        }

        bool q = t[i].kind == ASM_OPERAND_REG && (strchr(c, 'q') || strchr(c, 'Q'));
        int  r = q ? pick(pool_q, sizeof (pool_q) / sizeof (*pool_q), used)
                   : pick(pool, sizeof (pool) / sizeof (*pool), used);
        if (r == REG_NONE) {
            fail(err, err_size, "No register is left for constraint `%s`", ops[i].constraint);
            goto out;
        }
        used[r] = 1;
        t[i].reg = r;
    }

    /* 3. Input, which matches output operand, is in its register. */
    for (uint64_t i = 0; i < count; ++i) {
        const char *c = constraint_letters(ops[i].constraint);
        if ((t[i].kind != ASM_OPERAND_REG && t[i].kind != ASM_OPERAND_SSE) || t[i].reg != REG_NONE) {
            continue;
        }
        uint64_t m = (uint64_t) (*c - '0');
        if (m >= count || !ops[m].output || t[m].kind != t[i].kind) {
            fail(err, err_size, "Matching constraint `%s` refers to no output register", ops[i].constraint);
            goto out;
        }
        t[i].reg = t[m].reg;
    }

    for (uint64_t i = 0; i < count; ++i) {
        outs += has_value(&t[i]);
    }

    /* Stack is aligned to 16 bytes inside the function: return
       address, 6 saved registers and the frame. Frame keeps address
       of slots, values of outputs and number of taken label. */
    unsigned long long taken = 8 + (outs * 8);
    uint64_t           frame = taken + 8;
    if (frame % 16 != 8) {
        frame += 8;
    }

    emit("\t.text\n");
    emit("\t.globl %s\n", name);
    emit("\t.hidden %s\n", name);
    emit("\t.type %s, @function\n", name);
    emit("\t.p2align 4\n");
    emit("%s:\n", name);
    emit("\tpushq %%rbx\n\tpushq %%rbp\n\tpushq %%r12\n\tpushq %%r13\n\tpushq %%r14\n\tpushq %%r15\n");
    emit("\tsubq $%llu, %%rsp\n", (unsigned long long) frame);
    emit("\tmovq %%rdi, 0(%%rsp)\n");

    /* Operands. Matching inputs are loaded last, they overwrite
       their output registers. */
    for (int pass = 0; pass < 2; ++pass) {
        for (uint64_t i = 0; i < count; ++i) {
            const char *c        = constraint_letters(ops[i].constraint);
            bool        matching = !ops[i].output && *c >= '0' && *c <= '9';

            if (t[i].kind == ASM_OPERAND_IMM || t[i].kind == ASM_OPERAND_FLAG || matching != (pass == 1)) {
                continue;
            }

            emit("\tmovq 0(%%rsp), %%r11\n");

            if (t[i].kind == ASM_OPERAND_MEM) {
                emit("\tmovq %llu(%%r11), %%%s\n", (unsigned long long) i * 8, regs[t[i].reg].n64);
                continue;
            }

            if (t[i].kind == ASM_OPERAND_SSE) {
                char mem[32];
                snprintf(mem, sizeof (mem), "%llu(%%r11)", (unsigned long long) i * 8);
                if (ops[i].output && !t[i].rw) {
                    continue;
                }
                if (ops[i].output || ops[i].size > 8) {
                    emit("\tmovq %s, %%r11\n", mem);
                    snprintf(mem, sizeof (mem), "(%%r11)");
                }
                emit_sse_move(t[i].reg, ops[i].size, mem, /*store=*/0);
                continue;
            }

            if (ops[i].output) {
                if (!t[i].rw) {
                    continue;
                }
                emit("\tmovq %llu(%%r11), %%r11\n", (unsigned long long) i * 8);
                emit("\tmov%c (%%r11), %%%s\n", size_suffix(ops[i].size), reg_name(t[i].reg, ops[i].size));
                continue;
            }

            emit("\tmovq %llu(%%r11), %%%s\n", (unsigned long long) i * 8, regs[t[i].reg].n64);
        }
    }

    ++uid;
    if (!emit_template(templ, t, count, labels, labels_count, uid, err, err_size)) {
        goto out;
    }

    /* Flags first, `mov` does not change them. */
    uint64_t k = 0;
    for (uint64_t i = 0; i < count; ++i) {
        if (t[i].kind == ASM_OPERAND_FLAG) {
            emit("\tmovq $0, %llu(%%rsp)\n", (unsigned long long) (8 + (k * 8)));
            emit("\tset%s %llu(%%rsp)\n", flag_output(ops[i].constraint), (unsigned long long) (8 + (k * 8)));
        }
        k += has_value(&t[i]);
    }
    emit_save_outputs(t, count);
    emit("\tmovq $0, %llu(%%rsp)\n", taken);
    emit(".Lfcc_out%u:\n", uid);

    /* Stores through addresses. */
    k = 0;
    for (uint64_t i = 0; i < count; ++i) {
        /* SSE registers still keep their values. */
        if (ops[i].output && t[i].kind == ASM_OPERAND_SSE) {
            emit("\tmovq 0(%%rsp), %%r11\n");
            emit("\tmovq %llu(%%r11), %%r11\n", (unsigned long long) i * 8);
            emit_sse_move(t[i].reg, ops[i].size, "(%r11)", /*store=*/1);
            continue;
        }
        if (!has_value(&t[i])) {
            continue;
        }
        emit("\tmovq 0(%%rsp), %%r11\n");
        emit("\tmovq %llu(%%r11), %%r11\n", (unsigned long long) i * 8);
        emit("\tmovq %llu(%%rsp), %%rax\n", (unsigned long long) (8 + (k * 8)));
        emit("\tmov%c %%%s, (%%r11)\n", size_suffix(ops[i].size), reg_name(REG_RAX, ops[i].size));
        ++k;
    }
    emit("\tmovq %llu(%%rsp), %%rax\n", taken);

    emit("\taddq $%llu, %%rsp\n", (unsigned long long) frame);
    emit("\tpopq %%r15\n\tpopq %%r14\n\tpopq %%r13\n\tpopq %%r12\n\tpopq %%rbp\n\tpopq %%rbx\n");
    emit("\tret\n");
    /* Jumps out of the template return number of label. */
    for (uint64_t i = 0; i < labels_count; ++i) {
        emit(".Lfcc_goto%u_%llu:\n", uid, (unsigned long long) i);
        emit_save_outputs(t, count);
        emit("\tmovq $%llu, %llu(%%rsp)\n", (unsigned long long) i + 1, taken);
        emit("\tjmp .Lfcc_out%u\n", uid);
    }
    emit("\t.size %s, .-%s\n", name, name);
    emit("\t.section .note.GNU-stack,\"\",@progbits\n");
    ok = 1;

out:
    /* Function is not complete. */
    if (!ok && text) {
        text_len = start;
        text[start] = '\0';
    }
    weak_free(t);
    return ok;
}
