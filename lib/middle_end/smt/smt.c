/* smt.c - Translation validation of optimizations with an SMT solver.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* The function is executed symbolically: each symbol holds an SMT term
   over the inputs. Every computed value gets its own definition,

       (define-fun @d17 () (_ BitVec 32) (bvadd @d15 in4))

   so terms stay linear in the size of the executed code.

   Each statement has at most one pending state, the values and the path
   condition with which it is reached. Paths which come to the same
   statement are merged with `ite`, so branches do not multiply.
   Statements are executed in program order. A jump backwards is put
   aside until the body of its loop is done, then the next iteration
   starts. */

#include "middle_end/smt/smt.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "util/alloc.h"
#include "util/lexical.h"
#include "util/vector.h"
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define SMT_MAX_STEPS 100000

typedef const char *smt_term;

#define SMT_REG "(_ BitVec 64)"
#define SMT_MEM "(Array (_ BitVec 64) (_ BitVec 8))"
#define SMT_ZERO "#x0000000000000000"
#define SMT_ONE  "#x0000000000000001"
/* The only NaN pattern float operations produce in a model. */
#define SMT_NAN  "#x7fc00000"

/** Declared type of a variable. */
struct smt_type {
    enum data_type dt;
    uint64_t       ptr_depth;
    bool           array;
};

/**********************************************
 **              Configuration               **
 **********************************************/

static int              smt_enabled = -1;
static bool             smt_strict_mode;
static bool             smt_report_set;
static FILE            *smt_report;
static char             smt_solver_cmd[256] = "z3 -T:10";
static char             smt_dir[256];
static uint64_t         smt_bound = 8;
static uint64_t         smt_query_no;
static struct smt_stats smt_stats;

static void smt_env(void)
{
    if (smt_enabled >= 0) {
        return;
    }

    const char *v = getenv("FCC_VERIFY");
    const char *s = getenv("FCC_SMT_SOLVER");
    const char *d = getenv("FCC_SMT_DIR");
    const char *b = getenv("FCC_SMT_BOUND");

    smt_enabled     = v && *v && strcmp(v, "0") != 0;
    smt_strict_mode = v && strcmp(v, "strict") == 0;

    if (s && *s) {
        smt_verify_solver(s);
    }

    if (d && *d) {
        smt_verify_dump_dir(d);
    }

    if (b && *b) {
        smt_bound = strtoul(b, NULL, 10);
    }
}

bool smt_verify_enabled(void)
{
    smt_env();
    return smt_enabled;
}

void smt_verify_enable(bool on)
{
    smt_env();
    smt_enabled = on;
}

void smt_verify_strict(bool on)
{
    smt_env();
    smt_strict_mode = on;
}

void smt_verify_bound(uint64_t bound)
{
    smt_env();
    smt_bound = bound;
}

void smt_verify_report_to(FILE *stream)
{
    smt_report     = stream;
    smt_report_set = 1;
}

void smt_verify_solver(const char *cmd)
{
    snprintf(smt_solver_cmd, sizeof (smt_solver_cmd), "%s", cmd);
}

void smt_verify_dump_dir(const char *dir)
{
    snprintf(smt_dir, sizeof (smt_dir), "%s", dir ? dir : "");
    smt_query_no = 0;
}

struct smt_stats smt_verify_stats(void)
{
    return smt_stats;
}

void smt_verify_stats_reset(void)
{
    memset(&smt_stats, 0, sizeof (smt_stats));
}

const char *smt_result_str(enum smt_result r)
{
    switch (r) {
    case SMT_PROVED:      return "proved";
    case SMT_BOUNDED:     return "bounded";
    case SMT_REFUTED:     return "refuted";
    case SMT_UNKNOWN:     return "unknown";
    case SMT_UNSUPPORTED: return "unsupported";
    case SMT_NO_SOLVER:   return "no solver";
    default:              return "?";
    }
}

static FILE *smt_out(void)
{
    return smt_report_set ? smt_report : stderr;
}

/**********************************************
 **                 Terms                    **
 **********************************************/

struct smt_uf {
    char     *name;
    uint32_t  arity;
};

struct smt_ctx {
    /* Definitions of the model being built. */
    FILE             *defs;
    uint64_t          fresh;
    /* All strings, released at once. */
    vector_t(char *)  pool;
    vector_t(uint64_t) inputs;
    /* Why the code is not modeled, NULL if it is. */
    smt_term          unsupported;
    smt_term          trap;
    smt_term          cut;
    struct ir_fn_decl *decl;
    /* Types of variables by their indices, as declared. */
    vector_t(struct smt_type) types;
    /* Names of global objects and local bases, whose address is taken. */
    vector_t(char *)  addrs;
    /* Uninterpreted functions for calls. */
    vector_t(struct smt_uf) ufs;
    bool              memory;
    /* Floating point theory is used. */
    bool              fp;
};

static smt_term smt_vfmt(struct smt_ctx *ctx, const char *fmt, va_list ap)
{
    va_list copy;

    va_copy(copy, ap);
    int len = vsnprintf(NULL, 0, fmt, copy);
    va_end(copy);

    char *s = weak_malloc((size_t) len + 1);
    vsnprintf(s, (size_t) len + 1, fmt, ap);
    vector_push_back(ctx->pool, s);

    return s;
}

fmt(2, 3) static smt_term smt_fmt(struct smt_ctx *ctx, const char *fmt, ...)
{
    va_list ap;

    va_start(ap, fmt);
    smt_term s = smt_vfmt(ctx, fmt, ap);
    va_end(ap);

    return s;
}

/** New name for `expr` of sort `sort`. */
fmt(3, 4) static smt_term smt_def(struct smt_ctx *ctx, const char *sort, const char *fmt, ...)
{
    va_list ap;

    va_start(ap, fmt);
    smt_term expr = smt_vfmt(ctx, fmt, ap);
    va_end(ap);

    smt_term name = smt_fmt(ctx, "@d%lu", ctx->fresh++);
    fprintf(ctx->defs, "(define-fun %s () %s %s)\n", name, sort, expr);

    return name;
}

#define smt_bv(ctx, ...)   smt_def(ctx, SMT_REG, __VA_ARGS__)
#define smt_mem(ctx, ...)  smt_def(ctx, SMT_MEM, __VA_ARGS__)
#define smt_bool(ctx, ...) smt_def(ctx, "Bool", __VA_ARGS__)

static smt_term smt_or(struct smt_ctx *ctx, smt_term a, smt_term b)
{
    return strcmp(a, "false") == 0 ? b : smt_bool(ctx, "(or %s %s)", a, b);
}

static void smt_unsupported(struct smt_ctx *ctx, smt_term why)
{
    if (!ctx->unsupported) {
        ctx->unsupported = why;
    }
}

/** Remember a symbolic address name (global or local base). */
static void smt_remember_addr(struct smt_ctx *ctx, const char *name)
{
    vector_foreach(ctx->addrs, i) {
        if (!strcmp(vector_at(ctx->addrs, i), name)) {
            return;
        }
    }
    vector_push_back(ctx->addrs, strdup(name));
}

/** Remember an uninterpreted function (calls). */
static void smt_remember_uf(struct smt_ctx *ctx, const char *name, uint32_t arity)
{
    vector_foreach(ctx->ufs, i) {
        struct smt_uf *u = &vector_at(ctx->ufs, i);

        if (!strcmp(u->name, name) && u->arity == arity) {
            return;
        }
    }
    vector_push_back(ctx->ufs, ((struct smt_uf) { strdup(name), arity }));
}

/** Base address of a local array or of a local whose address is taken. */
static smt_term smt_local_base(struct smt_ctx *ctx, uint64_t idx)
{
    char name[64];

    snprintf(name, sizeof (name), "L%lu", (unsigned long) idx);
    smt_remember_addr(ctx, name);
    ctx->memory = 1;
    return smt_fmt(ctx, "|&L%lu|", (unsigned long) idx);
}

/**********************************************
 **                 Types                    **
 **********************************************/

/* As in the back ends, a value is held in a 64-bit register, extended
   according to the signedness of its type. Floats keep the IEEE-754
   bit pattern in the low 32 bits. */
static smt_term smt_convert(struct smt_ctx *ctx, enum data_type dt, smt_term v)
{
    if (dt == D_T_FLOAT) {
        return smt_bv(ctx, "((_ zero_extend 32) ((_ extract 31 0) %s))", v);
    }

    int  bits = 8 * (int) ir_type_size(dt);
    bool zext = dt == D_T_BOOL || data_type_is_unsigned(dt);

    if (bits >= 64) {
        return v;
    }

    return smt_bv(ctx, "((_ %s %d) ((_ extract %d 0) %s))",
        zext ? "zero_extend" : "sign_extend", 64 - bits, bits - 1, v);
}

/* Float value of the bit pattern in the low 32 bits of `v`. */
static smt_term smt_fp(struct smt_ctx *ctx, smt_term v)
{
    ctx->fp = 1;
    return smt_fmt(ctx, "((_ to_fp 8 24) ((_ extract 31 0) %s))", v);
}

/* cvtsi2ss: 32-bit signed integer, rounded to nearest. */
static smt_term smt_int_to_float(struct smt_ctx *ctx, smt_term v)
{
    ctx->fp = 1;
    return smt_bv(ctx, "((_ zero_extend 32) (fp.to_ieee_bv ((_ to_fp 8 24) RNE ((_ extract 31 0) %s))))", v);
}

/* cvttss2si with 64-bit destination: rounded towards zero, NaN and
   values out of range give the minimal integer. */
static smt_term smt_float_to_int(struct smt_ctx *ctx, smt_term v)
{
    smt_term f = smt_fp(ctx, v);

    /* 0x5f000000 is 2^63, 0xdf000000 is -2^63. */
    return smt_bv(ctx,
        "(ite (and (fp.geq %s ((_ to_fp 8 24) #xdf000000)) (fp.lt %s ((_ to_fp 8 24) #x5f000000))) "
        "((_ fp.to_sbv 64) RTZ %s) #x8000000000000000)", f, f, f);
}

static struct smt_type smt_type_of(struct smt_ctx *ctx, const struct ir_sym *sym)
{
    struct smt_type t = { .dt = D_T_UNKNOWN };

    if (sym->idx < ctx->types.count) {
        t = vector_at(ctx->types, sym->idx);
    }

    /* Not declared, as in IR built by hand. */
    if (t.dt == D_T_UNKNOWN) {
        t.dt        = sym->type_info.dt == D_T_UNKNOWN ? D_T_INT : sym->type_info.dt;
        t.ptr_depth = sym->type_info.ptr_depth;
    }

    return t;
}

static bool smt_type_modeled(struct smt_ctx *ctx, enum data_type dt)
{
    if (data_type_is_integral(dt) || dt == D_T_BOOL || dt == D_T_FLOAT) {
        return 1;
    }

    smt_unsupported(ctx, smt_fmt(ctx, "type %s", data_type_to_string(dt)));
    return 0;
}

/** Value of the variable itself. */
static smt_term smt_var_convert(struct smt_ctx *ctx, struct smt_type t, smt_term v)
{
    return t.ptr_depth > 0 ? v : smt_convert(ctx, t.dt, v);
}

static void smt_declare(struct smt_ctx *ctx, const struct ir_alloca *a)
{
    while (ctx->types.count <= a->idx) {
        struct smt_type none = { .dt = D_T_UNKNOWN };
        vector_push_back(ctx->types, none);
    }

    vector_at(ctx->types, a->idx) = (struct smt_type) { a->dt, a->ptr_depth, 0 };
}

static void smt_declare_vars(struct smt_ctx *ctx)
{
    for (struct ir_node *it = ctx->decl->args; it; it = it->next) {
        if (it->type == IR_ALLOCA) {
            smt_declare(ctx, it->ir);
        } else {
            smt_unsupported(ctx, "aggregate argument");
        }
    }

    for (struct ir_node *it = ctx->decl->body; it; it = it->next) {
        if (it->type == IR_ALLOCA) {
            smt_declare(ctx, it->ir);
        } else if (it->type == IR_ALLOCA_ARRAY) {
            struct ir_alloca_array *a = it->ir;
            /* Array name decays to a pointer to the first element. */
            struct ir_alloca        v = { .dt = a->dt, .ptr_depth = 1, .idx = a->idx };

            smt_declare(ctx, &v);
            vector_at(ctx->types, a->idx).array = 1;
            smt_local_base(ctx, a->idx);
        }
    }
}

/* Inputs are shared by both sides of a query. Arguments are told apart
   by position, other variables by their symbol index. The type is a
   part of the key, it is needed to print the value. */
static smt_term smt_input(struct smt_ctx *ctx, const struct ir_sym *sym)
{
    struct smt_type t     = smt_type_of(ctx, sym);
    uint64_t        pos   = 0;
    uint64_t        id    = sym->idx * 2;
    bool            known = 0;

    for (struct ir_node *it = ctx->decl->args; it; it = it->next, ++pos) {
        if (it->type == IR_ALLOCA && ((struct ir_alloca *) it->ir)->idx == sym->idx) {
            id = (pos * 2) + 1;
        }
    }

    uint64_t key = (id << 8) | (t.ptr_depth > 0 ? D_T_ULONG : t.dt);

    vector_foreach(ctx->inputs, i) {
        known |= vector_at(ctx->inputs, i) == key;
        if (known) {
            break;
        }
    }

    if (!known) {
        vector_push_back(ctx->inputs, key);
    }

    return smt_var_convert(ctx, t, smt_fmt(ctx, "in%lu", key));
}

/**********************************************
 **                 States                   **
 **********************************************/

/** Values of symbols, which were stored to, and the condition under
    which this state is reached. */
struct smt_state {
    bool      live;
    smt_term  pc;
    uint64_t  n;
    uint64_t  cap;
    uint64_t *sym;
    smt_term *val;
    /* NULL until the first store to memory. */
    smt_term  mem;
    /* History of calls, NULL until the first one. */
    smt_term  trace;
};

static smt_term smt_state_find(const struct smt_state *st, uint64_t sym)
{
    for (uint64_t i = 0; i < st->n; ++i) {
        if (st->sym[i] == sym) {
            return st->val[i];
        }
    }

    return NULL;
}

static smt_term smt_state_get(struct smt_ctx *ctx, const struct smt_state *st, const struct ir_sym *sym)
{
    smt_term v = smt_state_find(st, sym->idx);
    return v ? v : smt_input(ctx, sym);
}

static void smt_state_set(struct smt_state *st, uint64_t sym, smt_term val)
{
    for (uint64_t i = 0; i < st->n; ++i) {
        if (st->sym[i] == sym) {
            st->val[i] = val;
            return;
        }
    }

    if (st->n == st->cap) {
        st->cap = st->cap ? st->cap * 2 : 16;
        st->sym = weak_realloc(st->sym, st->cap * sizeof (uint64_t));
        st->val = weak_realloc(st->val, st->cap * sizeof (smt_term));
    }

    st->sym[st->n]   = sym;
    st->val[st->n++] = val;
}

static void smt_state_free(struct smt_state *st)
{
    weak_free(st->sym);
    weak_free(st->val);
    memset(st, 0, sizeof (*st));
}

/* Value of a variable, which is stored to on another path. */
static smt_term smt_initial(struct smt_ctx *ctx, uint64_t idx)
{
    struct ir_sym sym = { .idx = idx };
    return smt_input(ctx, &sym);
}

/** Join the path `from` into `to`. */
static void smt_state_merge(struct smt_ctx *ctx, struct smt_state *to, const struct smt_state *from, smt_term pc)
{
    if (!to->live) {
        for (uint64_t i = 0; i < from->n; ++i) {
            smt_state_set(to, from->sym[i], from->val[i]);
        }
        to->live = 1;
        to->pc   = pc;
        to->mem  = from->mem;
        to->trace = from->trace;
        return;
    }

    /* Symbols stored to on either of the paths. */
    for (uint64_t i = 0; i < from->n; ++i) {
        if (!smt_state_find(to, from->sym[i])) {
            smt_state_set(to, from->sym[i], smt_initial(ctx, from->sym[i]));
        }
    }

    for (uint64_t i = 0; i < to->n; ++i) {
        smt_term v = smt_state_find(from, to->sym[i]);

        if (!v) {
            v = smt_initial(ctx, to->sym[i]);
        }

        if (strcmp(v, to->val[i]) != 0) {
            to->val[i] = smt_bv(ctx, "(ite %s %s %s)", pc, v, to->val[i]);
        }
    }

    if (to->mem != from->mem) {
        to->mem = smt_mem(ctx, "(ite %s %s %s)", pc,
            from->mem ? from->mem : "mem0",
            to->mem   ? to->mem   : "mem0");
    }

    if (to->trace != from->trace) {
        to->trace = smt_bv(ctx, "(ite %s %s %s)", pc,
            from->trace ? from->trace : SMT_ZERO,
            to->trace   ? to->trace   : SMT_ZERO);
    }

    to->pc = smt_or(ctx, to->pc, pc);
}

/**********************************************
 **           Symbolic execution             **
 **********************************************/

/** Value of the variable named by `sym`, which may be dereferenced. */
static smt_term smt_var(struct smt_ctx *ctx, const struct smt_state *st, const struct ir_sym *sym)
{
    struct smt_type t = smt_type_of(ctx, sym);

    /* Address of a local, or the array itself (decays to base). */
    if (sym->addr_of || t.array) {
        return smt_local_base(ctx, sym->idx);
    }

    if (t.ptr_depth == 0 && !smt_type_modeled(ctx, t.dt)) {
        return NULL;
    }

    return smt_state_get(ctx, st, sym);
}

/** Bytes read or written through pointer `sym`, 0 if not modeled. */
static int smt_pointee_size(struct smt_ctx *ctx, const struct ir_sym *sym)
{
    struct smt_type t = smt_type_of(ctx, sym);

    if (t.ptr_depth == 0) {
        smt_unsupported(ctx, "dereference of a non-pointer");
        return 0;
    }

    if (t.ptr_depth > 1) {
        return 8;
    }

    return smt_type_modeled(ctx, t.dt) ? (int) ir_type_size(t.dt) : 0;
}

static smt_term smt_load(struct smt_ctx *ctx, const struct smt_state *st, const struct ir_sym *sym)
{
    smt_term addr  = smt_var(ctx, st, sym);
    int      bytes = addr ? smt_pointee_size(ctx, sym) : 0;
    smt_term mem   = st->mem ? st->mem : "mem0";
    smt_term v     = NULL;

    if (!bytes) {
        return NULL;
    }

    ctx->memory = 1;

    /* Little endian. */
    for (int i = 0; i < bytes; ++i) {
        smt_term byte = smt_fmt(ctx, "(select %s (bvadd %s #x%016x))", mem, addr, i);
        v = v ? smt_def(ctx, smt_fmt(ctx, "(_ BitVec %d)", 8 * (i + 1)), "(concat %s %s)", byte, v)
              : smt_def(ctx, "(_ BitVec 8)", "%s", byte);
    }

    if (bytes == 8) {
        return v;
    }

    struct smt_type t    = smt_type_of(ctx, sym);
    bool            zext = data_type_is_unsigned(t.dt);

    return smt_bv(ctx, "((_ %s %d) %s)", zext ? "zero_extend" : "sign_extend", 64 - (8 * bytes), v);
}

static bool smt_store_mem(struct smt_ctx *ctx, struct smt_state *st, const struct ir_sym *sym, smt_term v)
{
    smt_term addr  = smt_var(ctx, st, sym);
    int      bytes = addr ? smt_pointee_size(ctx, sym) : 0;

    if (!bytes) {
        return 0;
    }

    ctx->memory = 1;

    for (int i = 0; i < bytes; ++i) {
        st->mem = smt_mem(ctx, "(store %s (bvadd %s #x%016x) ((_ extract %d %d) %s))",
            st->mem ? st->mem : "mem0", addr, i, (8 * i) + 7, 8 * i, v);
    }

    return 1;
}

/* Unsigned operation is chosen by the back end, if either operand is
   a variable or pointee of unsigned type. */
static bool smt_is_unsigned(struct smt_ctx *ctx, struct ir_node *ir)
{
    if (ir->type != IR_SYM) {
        return 0;
    }

    struct ir_sym   *sym = ir->ir;
    struct smt_type  t   = smt_type_of(ctx, sym);

    return !sym->addr_of
        && t.ptr_depth <= (sym->deref ? 1 : 0)
        && data_type_is_unsigned(t.dt);
}

static smt_term smt_eval(struct smt_ctx *ctx, struct smt_state *st, struct ir_node *ir);

/** If `ir` is an array name (decays to base address), return element
    size in bytes. The IR adds an element index; the backend and this
    model scale it to a byte offset. 0 if not an array base. */
static int smt_array_elem_size(struct smt_ctx *ctx, struct ir_node *ir)
{
    if (ir->type != IR_SYM) {
        return 0;
    }

    struct ir_sym  *sym = ir->ir;
    struct smt_type t   = smt_type_of(ctx, sym);

    if (!t.array || sym->deref || sym->addr_of) {
        return 0;
    }

    /* Element is a pointer (stored as long) or a scalar. */
    return t.dt == D_T_LONG || t.ptr_depth > 1 ? 8 : (int) ir_type_size(t.dt);
}

static bool smt_is_cmp(enum token_type op)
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

/** Whether `ir` is a floating-point value (not a pointer). */
static bool smt_is_float(struct smt_ctx *ctx, struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM:
        return ((struct ir_imm *) ir->ir)->type == IMM_FLOAT;
    case IR_SYM: {
        struct ir_sym  *sym = ir->ir;
        struct smt_type t   = smt_type_of(ctx, sym);

        if (sym->addr_of) {
            return 0;
        }
        return t.ptr_depth <= (sym->deref ? 1 : 0) && t.dt == D_T_FLOAT;
    }
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;

        /* Comparisons yield an integer. */
        return !smt_is_cmp(bin->op) && smt_is_float(ctx, bin->lhs);
    }
    case IR_FN_CALL: {
        struct ir_fn_call *c = ir->ir;
        return c->type_info.dt == D_T_FLOAT && c->type_info.ptr_depth == 0;
    }
    default:
        return 0;
    }
}

/** Operand `v`, the value of `ir`, of a floating point operation. */
static smt_term smt_float_operand(struct smt_ctx *ctx, struct ir_node *ir, smt_term v)
{
    if (smt_is_float(ctx, ir)) {
        return smt_fp(ctx, v);
    }

    /* The back end converts immediates at full width. */
    ctx->fp = 1;
    return smt_fmt(ctx, ir->type == IR_IMM
        ? "((_ to_fp 8 24) RNE %s)"
        : "((_ to_fp 8 24) RNE ((_ extract 31 0) %s))", v);
}

/** A call may do anything. It extends the history of calls with the
    callee, the arguments and the memory it sees. The new memory and
    the returned value are unknown functions of that history, hence
    equal on both sides only if the same calls were made so far. */
static smt_term smt_eval_call(struct smt_ctx *ctx, struct smt_state *st, struct ir_fn_call *call)
{
    smt_term    args[32];
    uint32_t    n    = 0;
    /* A call through a pointer has the pointer as first argument. */
    const char *name = call->name && call->name[0] ? call->name : "indirect";

    for (struct ir_node *it = call->args; it; it = it->next) {
        if (n >= 32) {
            smt_unsupported(ctx, "too many call arguments");
            return NULL;
        }
        args[n] = smt_eval(ctx, st, it);
        if (!args[n]) {
            return NULL;
        }
        ++n;
    }

    smt_remember_uf(ctx, name, n);
    ctx->memory = 1;

    size_t len = strlen(name) + 128;
    for (uint32_t i = 0; i < n; ++i) {
        len += strlen(args[i]) + 1;
    }

    char *expr = weak_malloc(len);
    char *p    = expr;

    p += sprintf(p, "(|call:%s/%u| %s %s", name, n,
        st->trace ? st->trace : SMT_ZERO,
        st->mem   ? st->mem   : "mem0");
    for (uint32_t i = 0; i < n; ++i) {
        p += sprintf(p, " %s", args[i]);
    }
    *p++ = ')';
    *p   = '\0';

    vector_push_back(ctx->pool, expr);

    st->trace = smt_bv(ctx, "%s", expr);
    st->mem   = smt_mem(ctx, "(|call-mem| %s)", st->trace);

    return smt_bv(ctx, "(|call-ret| %s)", st->trace);
}

static smt_term smt_eval_bin_f(struct smt_ctx *ctx, struct ir_bin *bin, smt_term l, smt_term r)
{
    const char *op = NULL;

    l = smt_float_operand(ctx, bin->lhs, l);
    r = smt_float_operand(ctx, bin->rhs, r);

#define FCMP(fmt, ...) smt_bv(ctx, "(ite " fmt " " SMT_ONE " " SMT_ZERO ")", __VA_ARGS__)
#define TRUE_F "(not (fp.eq %s (_ +zero 8 24)))"

    switch (bin->op) {
    case TOK_PLUS:  op = "fp.add"; break;
    case TOK_MINUS: op = "fp.sub"; break;
    case TOK_STAR:  op = "fp.mul"; break;
    case TOK_SLASH: op = "fp.div"; break;
    case TOK_EQ:    return FCMP("(fp.eq %s %s)", l, r);
    case TOK_NEQ:   return FCMP("(not (fp.eq %s %s))", l, r);
    case TOK_LT:    return FCMP("(fp.lt %s %s)", l, r);
    case TOK_LE:    return FCMP("(fp.leq %s %s)", l, r);
    case TOK_GT:    return FCMP("(fp.gt %s %s)", l, r);
    case TOK_GE:    return FCMP("(fp.geq %s %s)", l, r);
    case TOK_AND:   return FCMP("(and " TRUE_F " " TRUE_F ")", l, r);
    case TOK_OR:    return FCMP("(or " TRUE_F " " TRUE_F ")", l, r);
    default:
        smt_unsupported(ctx, smt_fmt(ctx, "float operator %d", bin->op));
        return NULL;
    }

#undef FCMP
#undef TRUE_F

        smt_term res = smt_def(ctx, "(_ FloatingPoint 8 24)", "(%s RNE %s %s)", op, l, r);

        return smt_bv(ctx, "((_ zero_extend 32) (ite (fp.isNaN %s) " SMT_NAN " (fp.to_ieee_bv %s)))", res, res);
}

static smt_term smt_eval_bin_i(struct smt_ctx *ctx, struct smt_state *st, struct ir_bin *bin, smt_term l, smt_term r)
{
    smt_term z = SMT_ZERO;
    bool     u = smt_is_unsigned(ctx, bin->lhs) || smt_is_unsigned(ctx, bin->rhs);

#define ARITH(op) smt_bv(ctx, "(" op " %s %s)", l, r)
#define CMP(op)   smt_bv(ctx, "(ite (" op " %s %s) " SMT_ONE " " SMT_ZERO ")", l, r)

    switch (bin->op) {
    case TOK_PLUS:
    case TOK_MINUS: {
        /* IR uses element indices for local arrays; scale to bytes. */
        int es = smt_array_elem_size(ctx, bin->lhs);

        if (es > 1) {
            r = smt_bv(ctx, "(bvmul %s #x%016x)", r, es);
        } else {
            es = smt_array_elem_size(ctx, bin->rhs);
            if (es > 1) {
                l = smt_bv(ctx, "(bvmul %s #x%016x)", l, es);
            }
        }
        return bin->op == TOK_PLUS ? ARITH("bvadd") : ARITH("bvsub");
    }
    case TOK_STAR:    return ARITH("bvmul");
    case TOK_BIT_AND: return ARITH("bvand");
    case TOK_BIT_OR:  return ARITH("bvor");
    case TOK_XOR:     return ARITH("bvxor");
    /* The target takes the shift amount modulo 64. */
    case TOK_SHL:     return smt_bv(ctx, "(bvshl %s (bvand %s #x000000000000003f))", l, r);
    case TOK_SHR:     return smt_bv(ctx, "(%s %s (bvand %s #x000000000000003f))", u ? "bvlshr" : "bvashr", l, r);
    case TOK_EQ:      return CMP("=");
    case TOK_NEQ:     return CMP("distinct");
    case TOK_LT:      return u ? CMP("bvult") : CMP("bvslt");
    case TOK_LE:      return u ? CMP("bvule") : CMP("bvsle");
    case TOK_GT:      return u ? CMP("bvugt") : CMP("bvsgt");
    case TOK_GE:      return u ? CMP("bvuge") : CMP("bvsge");
    case TOK_AND:     return smt_bv(ctx, "(ite (and (distinct %s %s) (distinct %s %s)) " SMT_ONE " %s)", l, z, r, z, z);
    case TOK_OR:      return smt_bv(ctx, "(ite (or (distinct %s %s) (distinct %s %s)) " SMT_ONE " %s)", l, z, r, z, z);
    case TOK_SLASH:
    case TOK_MOD: {
        /* Only division by zero traps: the back end does not divide
           by -1, and SMT division gives the same results for it. */
        smt_term trap = smt_bool(ctx, "(and %s (= %s %s))", st->pc, r, z);

        ctx->trap = smt_or(ctx, ctx->trap, trap);

        if (bin->op == TOK_SLASH) {
            return u ? ARITH("bvudiv") : ARITH("bvsdiv");
        }
        return u ? ARITH("bvurem") : ARITH("bvsrem");
    }
    default:
        smt_unsupported(ctx, smt_fmt(ctx, "operator %d", bin->op));
        return NULL;
    }

#undef ARITH
#undef CMP

}

static smt_term smt_eval_bin(struct smt_ctx *ctx, struct smt_state *st, struct ir_bin *bin)
{
    smt_term l = smt_eval(ctx, st, bin->lhs);
    smt_term r = smt_eval(ctx, st, bin->rhs);
    bool     fl = smt_is_float(ctx, bin->lhs) || smt_is_float(ctx, bin->rhs);

    if (!l || !r) {
        return NULL;
    }

    /* IEEE-754 single precision, rounded to nearest, as SSE does.
       Comparisons yield a 0/1 integer. No float traps. */
    if (fl) {
        return smt_eval_bin_f(ctx, bin, l, r);
    }

    return smt_eval_bin_i(ctx, st, bin, l, r);
}

static smt_term smt_eval(struct smt_ctx *ctx, struct smt_state *st, struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM: {
        struct ir_imm *imm = ir->ir;
        int64_t        v   = 0;

        switch (imm->type) {
        case IMM_INT:  v = imm->imm.__int;  break;
        case IMM_LONG: v = imm->imm.__long; break;
        case IMM_BOOL: v = imm->imm.__bool; break;
        case IMM_CHAR: v = (int64_t) imm->imm.__char; break;
        case IMM_FLOAT: {
            /* IEEE-754 bit pattern in the low 32 bits. */
            union {
                float    f;
                uint32_t u;
            } bits = {
                .f = imm->imm.__float
            };
            if (isnan(bits.f)) {
                return smt_fmt(ctx, "#x%016lx", (uint64_t) 0x7fc00000);
            }
            return smt_fmt(ctx, "#x%016lx", (uint64_t) bits.u);
        }
        default:
            smt_unsupported(ctx, "unknown immediate");
            return NULL;
        }

        return smt_fmt(ctx, "#x%016lx", (uint64_t) v);
    }
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;

        return sym->deref ? smt_load(ctx, st, sym) : smt_var(ctx, st, sym);
    }
    case IR_BIN:
        return smt_eval_bin(ctx, st, ir->ir);
    case IR_ADDR: {
        struct ir_addr *addr = ir->ir;

        smt_remember_addr(ctx, addr->name);
        return smt_fmt(ctx, "|&%s|", addr->name);
    }
    case IR_FN_CALL:
        return smt_eval_call(ctx, st, ir->ir);
    default:
        smt_unsupported(ctx, smt_fmt(ctx, "IR node %d", ir->type));
        return NULL;
    }
}

/** Statement of the function body. */
struct smt_stmt {
    struct ir_node   *ir;
    /* Reached by forward jumps or falling through. */
    struct smt_state  in;
    /* Reached by jumps backwards. */
    struct smt_state  back;
    /* Last statement jumping back here. */
    uint64_t          loop_end;
    /* Iterations since the loop was entered. */
    uint64_t          iter;
};

struct smt_exec {
    struct smt_stmt *code;
    /* Body statements, plus one for the return. */
    uint64_t         n;
    /* No state is pending before this statement. */
    uint64_t         next;
    /* Returned value and condition of return. */
    struct smt_state ret;
    smt_term         ret_val;
    /* Memory on return. */
    char             mem[SMT_TERM_SIZE];
    /* Calls made until return. */
    char             trace[SMT_TERM_SIZE];
};

static struct ir_node *smt_jump_target(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_JUMP: return ((struct ir_jump *) ir->ir)->target;
    case IR_COND: return ((struct ir_cond *) ir->ir)->target;
    default:      return NULL;
    }
}

static uint64_t smt_index(struct smt_ctx *ctx, struct smt_exec *ex, struct ir_node *ir)
{
    for (uint64_t i = 0; i < ex->n; ++i) {
        if (ex->code[i].ir == ir) {
            return i;
        }
    }

    smt_unsupported(ctx, "jump out of the function");
    return ex->n;
}

/** Path with state `st` goes from statement `from` to `to`. */
static void smt_goto(struct smt_ctx *ctx, struct smt_exec *ex, uint64_t from, uint64_t to, const struct smt_state *st, smt_term pc)
{
    if (to >= ex->n) {
        smt_state_merge(ctx, &ex->ret, st, pc);
    } else if (to <= from) {
        smt_state_merge(ctx, &ex->code[to].back, st, pc);
    } else {
        smt_state_merge(ctx, &ex->code[to].in, st, pc);
    }
}

/** Next statement to execute, its state is in `in`. */
static bool smt_schedule(struct smt_ctx *ctx, struct smt_exec *ex, uint64_t *at)
{
    for (;;) {
        uint64_t i = ex->next;

        while (i < ex->n && !ex->code[i].in.live) {
            ++i;
        }

        /* Innermost loop, whose body is done. */
        uint64_t h = ex->n;

        for (uint64_t k = ex->n; k > 0; --k) {
            if (ex->code[k - 1].back.live && i > ex->code[k - 1].loop_end) {
                h = k - 1;
                break;
            }
        }

        if (h == ex->n) {
            if (i == ex->n) {
                return 0;
            }

            /* Not from a jump back: its loop is entered anew. */
            ex->code[i].iter = 0;
            *at = i;
            return 1;
        }

        struct smt_stmt *s = &ex->code[h];

        if (++s->iter > smt_bound) {
            ctx->cut = smt_or(ctx, ctx->cut, s->back.pc);
            smt_state_free(&s->back);
            continue;
        }

        smt_state_free(&s->in);
        s->in = s->back;
        memset(&s->back, 0, sizeof (s->back));

        ex->next = h;
        *at      = h;
        return 1;
    }
}

static void smt_step(struct smt_ctx *ctx, struct smt_exec *ex, uint64_t i)
{
    struct ir_node   *it = ex->code[i].ir;
    struct smt_state  st = ex->code[i].in;

    memset(&ex->code[i].in, 0, sizeof (st));
    ex->next = i + 1;

    switch (it->type) {
    case IR_ALLOCA:
    case IR_PHI:
    case IR_ALLOCA_ARRAY:
        smt_goto(ctx, ex, i, i + 1, &st, st.pc);
        break;
    case IR_STORE: {
        struct ir_store *store = it->ir;

        if (store->idx->type != IR_SYM) {
            smt_unsupported(ctx, "store to memory");
            break;
        }

        struct ir_sym *dst = store->idx->ir;
        smt_term       v   = smt_eval(ctx, &st, store->body);

        if (!v) {
            break;
        }

        struct smt_type to = smt_type_of(ctx, dst);

        if (to.dt == D_T_FLOAT && to.ptr_depth <= (dst->deref ? 1 : 0)) {
            if (!smt_is_float(ctx, store->body)) {
                v = store->body->type == IR_IMM
                    ? smt_bv(ctx, "((_ zero_extend 32) (fp.to_ieee_bv %s))",
                          smt_float_operand(ctx, store->body, v))
                    : smt_int_to_float(ctx, v);
            }
        } else if (smt_is_float(ctx, store->body)) {
            v = smt_float_to_int(ctx, v);
        }

        if (dst->deref) {
            if (!smt_store_mem(ctx, &st, dst, v)) {
                break;
            }
        } else {
            struct smt_type t = smt_type_of(ctx, dst);

            if (t.array) {
                smt_unsupported(ctx, "store to array name");
                break;
            }

            if (t.ptr_depth == 0 && !smt_type_modeled(ctx, t.dt)) {
                break;
            }

            smt_state_set(&st, dst->idx, smt_var_convert(ctx, t, v));
        }

        smt_goto(ctx, ex, i, i + 1, &st, st.pc);
        break;
    }
    case IR_JUMP: {
        uint64_t to = smt_index(ctx, ex, smt_jump_target(it));

        if (to <= i && ex->code[to].loop_end < i) {
            ex->code[to].loop_end = i;
        }

        smt_goto(ctx, ex, i, to, &st, st.pc);
        break;
    }
    case IR_COND: {
        smt_term v = smt_eval(ctx, &st, ((struct ir_cond *) it->ir)->cond);

        if (!v) {
            break;
        }

        if (smt_is_float(ctx, ((struct ir_cond *) it->ir)->cond)) {
            v = smt_float_to_int(ctx, v);
        }

        uint64_t to    = smt_index(ctx, ex, smt_jump_target(it));
        smt_term taken = smt_bool(ctx, "(distinct %s " SMT_ZERO ")", v);

        if (to <= i && ex->code[to].loop_end < i) {
            ex->code[to].loop_end = i;
        }

        smt_goto(ctx, ex, i, to,    &st, smt_bool(ctx, "(and %s %s)",       st.pc, taken));
        smt_goto(ctx, ex, i, i + 1, &st, smt_bool(ctx, "(and %s (not %s))", st.pc, taken));
        break;
    }
    case IR_RET: {
        struct ir_ret *ret = it->ir;
        smt_term       v   = SMT_ZERO;

        if (!ret->is_void && ret->body) {
            v = smt_eval(ctx, &st, ret->body);

            bool to_float = ctx->decl->ret_type == D_T_FLOAT && ctx->decl->ptr_depth == 0;

            if (v && to_float && !smt_is_float(ctx, ret->body)) {
                v = ret->body->type == IR_IMM
                    ? smt_bv(ctx, "((_ zero_extend 32) (fp.to_ieee_bv %s))",
                          smt_float_operand(ctx, ret->body, v))
                    : smt_int_to_float(ctx, v);
            } else if (v && !to_float && smt_is_float(ctx, ret->body)) {
                v = smt_float_to_int(ctx, v);
            }

            if (v && ctx->decl->ret_type != D_T_VOID && ctx->decl->ptr_depth == 0) {
                v = smt_convert(ctx, ctx->decl->ret_type, v);
            }
        }

        if (v) {
            ex->ret_val = strcmp(ex->ret_val, v) == 0 || !ex->ret.live
                ? v
                : smt_bv(ctx, "(ite %s %s %s)", st.pc, v, ex->ret_val);
            smt_state_merge(ctx, &ex->ret, &st, st.pc);
        }
        break;
    }
    case IR_FN_CALL:
        /* Void call: evaluate so argument terms and the UF appear. */
        if (!smt_eval(ctx, &st, it)) {
            break;
        }
        smt_goto(ctx, ex, i, i + 1, &st, st.pc);
        break;
    default:
        smt_unsupported(ctx, smt_fmt(ctx, "IR node %d", it->type));
        break;
    }

    smt_state_free(&st);
}

static void smt_exec(struct smt_ctx *ctx, struct smt_exec *ex)
{
    for (struct ir_node *it = ctx->decl->body; it; it = it->next) {
        ++ex->n;
    }

    ex->code    = weak_calloc(ex->n + 1, sizeof (struct smt_stmt));
    ex->ret_val = SMT_ZERO;

    uint64_t i = 0;

    for (struct ir_node *it = ctx->decl->body; it; it = it->next) {
        ex->code[i++].ir = it;
    }

    if (ex->n > 0) {
        ex->code[0].in.live = 1;
        ex->code[0].in.pc   = "true";
    }

    for (uint64_t steps = 0; !ctx->unsupported && smt_schedule(ctx, ex, &i); ++steps) {
        if (steps == SMT_MAX_STEPS) {
            smt_unsupported(ctx, "too long code");
            break;
        }

        smt_step(ctx, ex, i);
    }

    if (ex->ret.mem) {
        snprintf(ex->mem, sizeof (ex->mem), "%s", ex->ret.mem);
    }

    if (ex->ret.trace) {
        snprintf(ex->trace, sizeof (ex->trace), "%s", ex->ret.trace);
    }

    for (i = 0; i < ex->n; ++i) {
        smt_state_free(&ex->code[i].in);
        smt_state_free(&ex->code[i].back);
    }

    smt_state_free(&ex->ret);
    weak_free(ex->code);
}

bool smt_build(struct ir_fn_decl *decl, struct smt_model *smt)
{
    struct smt_ctx  ctx = { .decl = decl, .trap = "false", .cut = "false" };
    struct smt_exec ex  = { .mem = "mem0", .trace = SMT_ZERO };
    size_t          len = 0;

    smt_env();
    memset(smt, 0, sizeof (*smt));
    smt->name = strdup(decl->name);
    ctx.defs  = open_memstream(&smt->defs, &len);

    if (decl->ret_type != D_T_VOID && decl->ptr_depth == 0) {
        smt_type_modeled(&ctx, decl->ret_type);
    }

    smt_declare_vars(&ctx);

    if (!ctx.unsupported) {
        smt_exec(&ctx, &ex);
    }

    fclose(ctx.defs);

    if (ctx.unsupported) {
        smt->unsupported = strdup(ctx.unsupported);
    } else {
        snprintf(smt->ret,  sizeof (smt->ret),  "%s", ex.ret_val);
        snprintf(smt->trap, sizeof (smt->trap), "%s", ctx.trap);
        snprintf(smt->cut,  sizeof (smt->cut),  "%s", ctx.cut);
        snprintf(smt->mem,  sizeof (smt->mem),  "%s", ex.mem);
        snprintf(smt->trace, sizeof (smt->trace), "%s", ex.trace);
    }

    smt->inputs       = ctx.inputs.data;
    smt->inputs_count = ctx.inputs.count;
    smt->addrs        = ctx.addrs.data;
    smt->addrs_count  = ctx.addrs.count;
    smt->memory       = ctx.memory;
    smt->fp           = ctx.fp;

    if (ctx.ufs.count) {
        smt->ufs        = weak_malloc(ctx.ufs.count * sizeof (char *));
        smt->uf_arities = weak_malloc(ctx.ufs.count * sizeof (uint32_t));
        smt->ufs_count  = ctx.ufs.count;
        vector_foreach(ctx.ufs, i) {
            smt->ufs[i]        = vector_at(ctx.ufs, i).name;
            smt->uf_arities[i] = vector_at(ctx.ufs, i).arity;
        }
    }
    vector_free(ctx.ufs);
    vector_free(ctx.types);

    vector_foreach(ctx.pool, i) {
        weak_free(vector_at(ctx.pool, i));
    }
    vector_free(ctx.pool);

    return !smt->unsupported;
}

void smt_free(struct smt_model *smt)
{
    free(smt->name);
    free(smt->defs);
    free(smt->unsupported);
    weak_free(smt->inputs);

    for (uint64_t i = 0; i < smt->addrs_count; ++i) {
        free(smt->addrs[i]);
    }
    weak_free(smt->addrs);

    for (uint64_t i = 0; i < smt->ufs_count; ++i) {
        free(smt->ufs[i]);
    }
    weak_free(smt->ufs);
    weak_free(smt->uf_arities);
    memset(smt, 0, sizeof (*smt));
}

/**********************************************
 **                 Solving                  **
 **********************************************/

/** Query about a pair of models. */
struct smt_query {
    const struct smt_model *a;
    const struct smt_model *b;
    char                    name[128];
    /* Union of the inputs of both. */
    vector_t(uint64_t)      inputs;
};

/* Terms of a model, as they are named in the query. */
static void smt_put(FILE *f, const char *s, char side)
{
    for (; *s; ++s) {
        fputc(*s == '@' ? side : *s, f);
    }
}

static struct smt_query smt_query_init(const struct smt_model *a, const struct smt_model *b)
{
    struct smt_query q = { .a = a, .b = b };

    snprintf(q.name, sizeof (q.name), "%s%s%s", b->pass ? b->pass : "", b->pass ? " " : "", a->name);

    for (uint64_t i = 0; i < a->inputs_count; ++i) {
        vector_push_back(q.inputs, a->inputs[i]);
    }

    for (uint64_t i = 0; i < b->inputs_count; ++i) {
        bool known = 0;

        vector_foreach(q.inputs, k) {
            known |= vector_at(q.inputs, k) == b->inputs[i];
        }

        if (!known) {
            vector_push_back(q.inputs, b->inputs[i]);
        }
    }

    return q;
}

static void smt_name_to_path(char *s)
{
    char *out = s;

    for (char *in = s; *in; ++in) {
        bool ok = (*in >= 'a' && *in <= 'z') || (*in >= 'A' && *in <= 'Z') || (*in >= '0' && *in <= '9');

        if (ok) {
            *out++ = *in;
        } else if (out > s && out[-1] != '_') {
            *out++ = '_';
        }
    }

    while (out > s && out[-1] == '_') {
        --out;
    }

    *out = '\0';
}

/* History of calls, memory and arguments give the new history. */
static void smt_declare_call(FILE *f, const char *name, uint32_t arity)
{
    fprintf(f, "(declare-fun |call:%s/%u| (" SMT_REG " " SMT_MEM, name, arity);

    for (uint32_t i = 0; i < arity; ++i) {
        fprintf(f, " %s", SMT_REG);
    }

    fprintf(f, ") " SMT_REG ")\n");
}

static bool smt_write_query(struct smt_query *q, const char *path, const char *what, const char *meaning, const char *goal)
{
    FILE *f = fopen(path, "w");

    if (!f) {
        return 0;
    }

    fprintf(f, "; proof: %s\n", q->name);
    fprintf(f, "; check: %s, %s\n", what, meaning);
    bool memory = q->a->memory || q->b->memory;
    bool calls  = q->a->ufs_count || q->b->ufs_count;

    if (q->a->fp || q->b->fp) {
        fprintf(f, "(set-logic ALL)\n");
    } else if (memory && calls) {
        fprintf(f, "(set-logic QF_AUFBV)\n");
    } else if (memory) {
        fprintf(f, "(set-logic QF_ABV)\n");
    } else if (calls) {
        fprintf(f, "(set-logic QF_UFBV)\n");
    } else {
        fprintf(f, "(set-logic QF_BV)\n");
    }
    fprintf(f, "(set-option :produce-models true)\n");

    vector_foreach(q->inputs, i) {
        fprintf(f, "(declare-const in%lu " SMT_REG ")\n", vector_at(q->inputs, i));
    }

    if (memory) {
        fprintf(f, "(declare-const mem0 " SMT_MEM ")\n");
    }

    /* Addresses of global objects and local bases. */
    for (uint64_t i = 0; i < q->a->addrs_count; ++i) {
        fprintf(f, "(declare-const |&%s| " SMT_REG ")\n", q->a->addrs[i]);
    }

    for (uint64_t i = 0; i < q->b->addrs_count; ++i) {
        bool known = 0;

        for (uint64_t k = 0; k < q->a->addrs_count; ++k) {
            known |= !strcmp(q->a->addrs[k], q->b->addrs[i]);
        }

        if (!known) {
            fprintf(f, "(declare-const |&%s| " SMT_REG ")\n", q->b->addrs[i]);
        }
    }

    /* Uninterpreted functions for calls. */
    if (calls) {
        fprintf(f, "(declare-fun |call-mem| (" SMT_REG ") " SMT_MEM ")\n");
        fprintf(f, "(declare-fun |call-ret| (" SMT_REG ") " SMT_REG ")\n");
    }

    for (uint64_t i = 0; i < q->a->ufs_count; ++i) {
        smt_declare_call(f, q->a->ufs[i], q->a->uf_arities[i]);
    }

    for (uint64_t i = 0; i < q->b->ufs_count; ++i) {
        bool known = 0;

        for (uint64_t k = 0; k < q->a->ufs_count; ++k) {
            known |= !strcmp(q->a->ufs[k], q->b->ufs[i])
                  && q->a->uf_arities[k] == q->b->uf_arities[i];
        }

        if (!known) {
            smt_declare_call(f, q->b->ufs[i], q->b->uf_arities[i]);
        }
    }

    fprintf(f, "\n; ===== ORIGINAL PROGRAM =====\n");
    smt_put(f, q->a->defs, 'a');
    fprintf(f, "\n; ===== OPTIMIZED PROGRAM =====\n");
    smt_put(f, q->b->defs, 'b');

    fprintf(f, "(assert %s)\n", goal);
    fprintf(f, "(check-sat)\n");
    fprintf(f, "(get-value (");

    vector_foreach(q->inputs, i) {
        fprintf(f, "in%lu ", vector_at(q->inputs, i));
    }

    smt_put(f, q->a->ret, 'a');
    fputc(' ', f);
    smt_put(f, q->b->ret, 'b');
    fprintf(f, "))\n(exit)\n");
    fclose(f);

    return 1;
}

static char *smt_run(const char *path)
{
    char   cmd[1024] = {0};
    char  *out       = NULL;
    size_t len       = 0;
    char   buf[4096] = {0};
    size_t n         = 0;

    snprintf(cmd, sizeof (cmd), "%s '%s' 2>&1", smt_solver_cmd, path);

    FILE *p = popen(cmd, "r");

    if (!p) {
        return NULL;
    }

    FILE *mem = open_memstream(&out, &len);

    while ((n = fread(buf, 1, sizeof (buf), p)) > 0) {
        fwrite(buf, 1, n, mem);
    }

    fclose(mem);
    pclose(p);

    return out;
}

/** Value of `term` in the model printed by the solver. */
static bool smt_model_value(const char *out, smt_term term, uint64_t *value)
{
    char        key[128] = {0};
    const char *at       = NULL;

    snprintf(key, sizeof (key), "(%s ", term);

    if (!(at = strstr(out, key))) {
        return 0;
    }

    at += strlen(key);

    while (*at == ' ' || *at == '\n') {
        ++at;
    }

    if (strncmp(at, "#x", 2) == 0) {
        *value = strtoull(at + 2, NULL, 16);
        return 1;
    }

    if (strncmp(at, "#b", 2) == 0) {
        *value = strtoull(at + 2, NULL, 2);
        return 1;
    }

    return 0;
}

static void smt_report_value(FILE *f, const char *out, const char *term, const char *label, enum data_type dt)
{
    uint64_t v = 0;

    if (!smt_model_value(out, term, &v)) {
        return;
    }

    if (data_type_is_unsigned(dt)) {
        fprintf(f, "[z3]    %-24s = %lu (0x%lx)\n", label, v, v);
    } else {
        fprintf(f, "[z3]    %-24s = %ld (0x%lx)\n", label, (int64_t) v, v);
    }
}

/** Name of a term of one side of the query. */
static const char *smt_side_term(char *buf, const char *term, char side)
{
    snprintf(buf, SMT_TERM_SIZE, "%s", term);

    if (buf[0] == '@') {
        buf[0] = side;
    }

    return buf;
}

static void smt_report_model(struct smt_query *q, const char *out)
{
    FILE *f = smt_out();
    char  term[SMT_TERM_SIZE];
    char  label[64];

    if (!f) {
        return;
    }

    fprintf(f, "[z3]  counterexample:\n");

    vector_foreach(q->inputs, i) {
        uint64_t key = vector_at(q->inputs, i);

        snprintf(term, sizeof (term), "in%lu", key);

        uint64_t id = key >> 8;

        if (id & 1) {
            snprintf(label, sizeof (label), "argument %lu", id / 2);
        } else {
            snprintf(label, sizeof (label), "t%lu (uninitialized)", id / 2);
        }

        smt_report_value(f, out, term, label, key & 0xff);
    }

    smt_report_value(f, out, smt_side_term(term, q->a->ret, 'a'), "returned (before)", D_T_LONG);
    smt_report_value(f, out, smt_side_term(term, q->b->ret, 'b'), "returned (after)", D_T_LONG);
}

/** Ask the solver whether `goal` is satisfiable: SMT_PROVED if it is
    not, SMT_REFUTED if it is. */
static enum smt_result smt_solve(struct smt_query *q, const char *what, const char *meaning, const char *goal)
{
    char            path[1024] = {0};
    char            base[256]  = {0};
    char            tmp[512]   = {0};
    char           *out        = NULL;
    enum smt_result r          = SMT_NO_SOLVER;
    FILE           *f          = smt_out();

    if (smt_dir[0]) {
        snprintf(base, sizeof (base), "%04lu_%s_%s", smt_query_no++, q->name, what);
        smt_name_to_path(base);
        snprintf(path, sizeof (path), "%s/%s.smt2", smt_dir, base);
    } else {
        const char *t  = getenv("TMPDIR");
        int         fd = -1;

        snprintf(tmp, sizeof (tmp), "%s/fcc_smt_XXXXXX", t && *t ? t : "/tmp");

        if ((fd = mkstemp(tmp)) < 0) {
            return SMT_NO_SOLVER;
        }

        close(fd);
        snprintf(path, sizeof (path), "%s.smt2", tmp);
    }

    if (smt_write_query(q, path, what, meaning, goal) && (out = smt_run(path))) {
        const char *s = out;

        while (*s == ' ' || *s == '\n') {
            ++s;
        }

        if (strncmp(s, "unsat", 5) == 0) {
            r = SMT_PROVED;
        } else if (strncmp(s, "sat", 3) == 0) {
            r = SMT_REFUTED;
        } else if (strncmp(s, "unknown", 7) == 0 || strncmp(s, "timeout", 7) == 0) {
            r = SMT_UNKNOWN;
        }

        /* Answer of the solver next to the query. */
        if (smt_dir[0]) {
            char  out_path[1024] = {0};
            FILE *o              = NULL;

            snprintf(out_path, sizeof (out_path), "%s/%s.out", smt_dir, base);

            /* Values are asked for in case of sat, otherwise the
               solver complains there is no model. Only the answer
               is kept then. */
            if ((o = fopen(out_path, "w"))) {
                if (r == SMT_REFUTED) {
                    fputs(out, o);
                } else {
                    fprintf(o, "%.*s\n", (int) strcspn(s, "\n"), s);
                }
                fclose(o);
            }
        }
    }

    if (r == SMT_REFUTED && strcmp(what, "equiv") == 0) {
        smt_report_model(q, out);
    }

    if (f && smt_dir[0] && r != SMT_PROVED && strcmp(what, "equiv") == 0) {
        fprintf(f, "[z3]  query: %s\n", path);
    }

    if (f && r == SMT_NO_SOLVER) {
        fprintf(f, "[z3] `%s` failed: %.200s\n", smt_solver_cmd, out ? out : "cannot run");
    }

    if (!smt_dir[0]) {
        unlink(path);
        unlink(tmp);
    }

    free(out);
    return r;
}

/** Ask for an input, on which the models differ. Then, if there is
    none, find out how much of the inputs that covers. */
static enum smt_result smt_check(struct smt_query *q)
{
    char  a_trap[SMT_TERM_SIZE];
    char  a_cut[SMT_TERM_SIZE];
    char  a_ret[SMT_TERM_SIZE];
    char  b_trap[SMT_TERM_SIZE];
    char  b_cut[SMT_TERM_SIZE];
    char  b_ret[SMT_TERM_SIZE];
    char  goal[768];
    char  a_tr[SMT_TERM_SIZE];
    char  b_tr[SMT_TERM_SIZE];
    char  calls[64] = "";
    char  a_mem[SMT_TERM_SIZE];
    char  b_mem[SMT_TERM_SIZE];
    char  mem[64] = "";

    smt_side_term(a_trap, q->a->trap, 'a');
    smt_side_term(a_cut,  q->a->cut,  'a');
    smt_side_term(a_ret,  q->a->ret,  'a');
    smt_side_term(b_trap, q->b->trap, 'b');
    smt_side_term(b_cut,  q->b->cut,  'b');
    smt_side_term(b_ret,  q->b->ret,  'b');

    /* The new code has to finish within the bound too, otherwise a
       loop which no longer terminates would go unnoticed. */
    smt_side_term(a_mem,  q->a->mem,  'a');
    smt_side_term(b_mem,  q->b->mem,  'b');

    if (q->a->memory || q->b->memory) {
        snprintf(mem, sizeof (mem), "(distinct %s %s)", a_mem, b_mem);
    }

    smt_side_term(a_tr, q->a->trace, 'a');
    smt_side_term(b_tr, q->b->trace, 'b');

    if (q->a->ufs_count || q->b->ufs_count) {
        snprintf(calls, sizeof (calls), "(distinct %s %s)", a_tr, b_tr);
    }

    snprintf(goal, sizeof (goal), "(and (not %s) (not %s) (or %s %s (distinct %s %s) %s %s))",
        a_trap, a_cut, b_cut, b_trap, a_ret, b_ret, mem, calls);

    enum smt_result r = smt_solve(q, "equiv",
        "unsat: within the loop bound the results are the same, unless the original traps", goal);

    if (r != SMT_PROVED || strcmp(a_cut, "false") == 0) {
        return r;
    }

    r = smt_solve(q, "bound", "unsat: no input needs more iterations than the bound", a_cut);

    if (r == SMT_PROVED || r == SMT_NO_SOLVER) {
        return r;
    }

    snprintf(goal, sizeof (goal), "(not %s)", a_cut);
    r = smt_solve(q, "cover", "unsat: no input is within the bound, nothing was checked", goal);

    return r == SMT_REFUTED ? SMT_BOUNDED : SMT_UNKNOWN;
}

static enum smt_result smt_account(const char *name, enum smt_result r, const char *note)
{
    FILE *f = smt_out();

    switch (r) {
    case SMT_PROVED:      ++smt_stats.proved;      break;
    case SMT_BOUNDED:     ++smt_stats.bounded;     break;
    case SMT_REFUTED:     ++smt_stats.refuted;     break;
    case SMT_UNKNOWN:     ++smt_stats.unknown;     break;
    case SMT_UNSUPPORTED: ++smt_stats.unsupported; break;
    case SMT_NO_SOLVER:   ++smt_stats.no_solver;   break;
    }

    if (f) {
        const char *color = r == SMT_REFUTED ? color_red : r == SMT_PROVED ? color_green : "";

        fprintf(f, "[z3] %-40s %s%s%s", name, color, smt_result_str(r), *color ? color_end : "");

        if (r == SMT_BOUNDED) {
            fprintf(f, " (loops checked up to %lu iterations)", smt_bound);
        }

        if (note) {
            fprintf(f, ": %s", note);
        }

        fputc('\n', f);
    }

    return r;
}

enum smt_result smt_verify(const struct smt_model *before, const struct smt_model *after)
{
    smt_env();

    struct smt_query q    = smt_query_init(before, after);
    const char      *why  = before->unsupported ? before->unsupported : after->unsupported;
    enum smt_result  r    = SMT_UNSUPPORTED;

    if (why) {
        r = smt_account(q.name, SMT_UNSUPPORTED, why);
    } else if (!strcmp(before->defs, after->defs) && !strcmp(before->ret,  after->ret) &&
               !strcmp(before->trap, after->trap) && !strcmp(before->cut,  after->cut) &&
               !strcmp(before->mem,  after->mem)  && !strcmp(before->trace, after->trace)) {
        ++smt_stats.unchanged;
        r = strcmp(before->cut, "false") == 0 ? SMT_PROVED : SMT_BOUNDED;
    } else {
        r = smt_account(q.name, smt_check(&q), NULL);
    }

    vector_free(q.inputs);

    if (r == SMT_REFUTED && smt_strict_mode) {
        fprintf(stderr, "[z3] %s: miscompilation found, aborting\n", before->name);
        abort();
    }

    return r;
}

void smt_verify_pass(struct ir_unit *ir, void (*pass)(struct ir_unit *), const char *name)
{
    if (!smt_verify_enabled()) {
        pass(ir);
        return;
    }

    vector_t(struct smt_model) models = {0};

    for (struct ir_node *it = ir->fn_decls; it; it = it->next) {
        struct smt_model model = {
            .pass = name
        };
        smt_build(it->ir, &model);
        vector_push_back(models, model);
    }

    pass(ir);

    uint64_t i = 0ULL;
    for (struct ir_node *it = ir->fn_decls; it; it = it->next, ++i) {
        struct smt_model model = {
            .pass = name
        };
        smt_build(it->ir, &model);
        smt_verify(&vector_at(models, i), &model);
        smt_free(&model);
    }

    vector_foreach(models, i) {
        smt_free(&vector_at(models, i));
    }
    vector_free(models);
}
