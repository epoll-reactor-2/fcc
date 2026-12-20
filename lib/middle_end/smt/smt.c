/* smt.c - Translation validation of optimizations with an SMT solver.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* Code is executed symbolically: each symbol holds an SMT term over
   the values at the beginning of the code. Every computed value gets
   its own definition,

       (define-fun d17 () (_ BitVec 32) (bvadd d15 in_t3))

   so terms stay linear in the size of the code. A branch splits the
   execution in two paths, each with its path condition. Paths which
   meet at the end of a region are merged with `ite` on the path
   condition. The number of paths is limited, as it may grow
   exponentially with the number of branches.

   Each proof obligation is a separate query, asserting the negation
   of what is proved. */

#include "middle_end/smt/smt.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir.h"
#include "util/alloc.h"
#include "util/lexical.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define SMT_MAX_STOPS  4
#define SMT_MAX_PATHS  4096
#define SMT_MAX_STEPS  200000
#define SMT_MAX_WATCH  64

typedef const char *smt_term;

/**********************************************
 **              Configuration               **
 **********************************************/

static int              smt_enabled = -1;
static bool             smt_strict_mode;
static bool             smt_report_set;
static FILE            *smt_report;
static char             smt_solver_cmd[256] = "z3 -T:10";
static char             smt_dir[256];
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

    smt_enabled     = v && *v && strcmp(v, "0") != 0;
    smt_strict_mode = v && strcmp(v, "strict") == 0;

    if (s && *s) {
        smt_verify_solver(s);
    }

    if (d && *d) {
        smt_verify_dump_dir(d);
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

struct smt_watch {
    smt_term label;
    smt_term term;
};

struct smt_ctx {
    /* Declarations and definitions shared by all queries. */
    FILE            *defs;
    char            *defs_buf;
    size_t           defs_len;
    uint64_t         fresh;
    /* Prefix identifying the program side currently being symbolically executed. */
    const char      *side;
    /* All strings, released at once. */
    char           **pool;
    uint64_t         pool_n;
    uint64_t         pool_cap;
    /* Why the code is not modeled, NULL if it is. */
    smt_term         unsupported;
    /* Values shown with a counterexample. */
    struct smt_watch watch[SMT_MAX_WATCH];
    uint64_t         watch_n;
};

static void smt_ctx_init(struct smt_ctx *ctx)
{
    memset(ctx, 0, sizeof (*ctx));
    ctx->defs = open_memstream(&ctx->defs_buf, &ctx->defs_len);
}

static void smt_side(struct smt_ctx *ctx, const char *side)
{
    ctx->side = side;
    fprintf(ctx->defs, "\n; ===== %s PROGRAM =====\n", side ? side : "SHARED");
}

static void smt_ctx_free(struct smt_ctx *ctx)
{
    fclose(ctx->defs);
    free(ctx->defs_buf);

    for (uint64_t i = 0; i < ctx->pool_n; ++i) {
        weak_free(ctx->pool[i]);
    }

    weak_free(ctx->pool);
}

static smt_term smt_vfmt(struct smt_ctx *ctx, const char *fmt, va_list ap)
{
    va_list copy;

    va_copy(copy, ap);
    int len = vsnprintf(NULL, 0, fmt, copy);
    va_end(copy);

    char *s = weak_malloc((size_t) len + 1);
    vsnprintf(s, (size_t) len + 1, fmt, ap);

    if (ctx->pool_n == ctx->pool_cap) {
        ctx->pool_cap = ctx->pool_cap ? ctx->pool_cap * 2 : 64;
        ctx->pool     = weak_realloc(ctx->pool, ctx->pool_cap * sizeof (char *));
    }

    ctx->pool[ctx->pool_n++] = s;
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

    smt_term name = smt_fmt(ctx, "d%lu", ctx->fresh++);
    fprintf(ctx->defs, "(define-fun %s () %s %s)\n", name, sort, expr);

    return name;
}

#define smt_bv(ctx, ...)   smt_def(ctx, "(_ BitVec 32)", __VA_ARGS__)
#define smt_bool(ctx, ...) smt_def(ctx, "Bool", __VA_ARGS__)

static smt_term smt_imm(struct smt_ctx *ctx, uint32_t v)
{
    return smt_fmt(ctx, "#x%08x", v);
}

static void smt_watch(struct smt_ctx *ctx, smt_term label, smt_term term)
{
    if (ctx->watch_n < SMT_MAX_WATCH) {
        ctx->watch[ctx->watch_n++] = (struct smt_watch) { label, term };
    }
}

/** Unconstrained 32-bit value. */
static smt_term smt_const(struct smt_ctx *ctx, smt_term name, smt_term label)
{
    fprintf(ctx->defs, "(declare-const %s (_ BitVec 32))\n", name);
    smt_watch(ctx, label, name);
    return name;
}

static void smt_unsupported(struct smt_ctx *ctx, smt_term why)
{
    if (!ctx->unsupported) {
        ctx->unsupported = why;
    }
}

/**********************************************
 **                 States                   **
 **********************************************/

/** Symbol -> term. */
struct smt_map {
    uint64_t  n;
    uint64_t  cap;
    uint64_t *sym;
    smt_term *val;
};

static smt_term smt_map_find(const struct smt_map *m, uint64_t sym)
{
    for (uint64_t i = 0; i < m->n; ++i) {
        if (m->sym[i] == sym) {
            return m->val[i];
        }
    }

    return NULL;
}

static void smt_map_set(struct smt_map *m, uint64_t sym, smt_term val)
{
    for (uint64_t i = 0; i < m->n; ++i) {
        if (m->sym[i] == sym) {
            m->val[i] = val;
            return;
        }
    }

    if (m->n == m->cap) {
        m->cap = m->cap ? m->cap * 2 : 16;
        m->sym = weak_realloc(m->sym, m->cap * sizeof (uint64_t));
        m->val = weak_realloc(m->val, m->cap * sizeof (smt_term));
    }

    m->sym[m->n]   = sym;
    m->val[m->n++] = val;
}

static void smt_map_copy(struct smt_map *dst, const struct smt_map *src)
{
    memset(dst, 0, sizeof (*dst));

    for (uint64_t i = 0; i < src->n; ++i) {
        smt_map_set(dst, src->sym[i], src->val[i]);
    }
}

static void smt_map_free(struct smt_map *m)
{
    weak_free(m->sym);
    weak_free(m->val);
    memset(m, 0, sizeof (*m));
}

/** Values at the beginning of the code, declared on first use. */
struct smt_input {
    const char     *prefix;
    struct smt_map  map;
};

/** Values at some point of the code. Symbols not stored to yet have
    their input values. */
struct smt_state {
    struct smt_input *in;
    struct smt_map    map;
    /* Stores to `pin` are ignored. */
    bool              pinned;
    uint64_t          pin;
};

static smt_term smt_input_get(struct smt_ctx *ctx, struct smt_input *in, uint64_t sym)
{
    smt_term v = smt_map_find(&in->map, sym);

    if (!v) {
        v = smt_const(ctx, smt_fmt(ctx, "%s_t%lu", in->prefix, sym),
                           smt_fmt(ctx, "t%lu (%s)", sym, in->prefix));
        smt_map_set(&in->map, sym, v);
    }

    return v;
}

static struct smt_state smt_state_init(struct smt_input *in)
{
    return (struct smt_state) { .in = in };
}

static smt_term smt_state_get(struct smt_ctx *ctx, struct smt_state *st, uint64_t sym)
{
    smt_term v = smt_map_find(&st->map, sym);
    return v ? v : smt_input_get(ctx, st->in, sym);
}

static void smt_state_set(struct smt_state *st, uint64_t sym, smt_term val)
{
    if (st->pinned && st->pin == sym) {
        return;
    }

    smt_map_set(&st->map, sym, val);
}

static void smt_state_copy(struct smt_state *dst, const struct smt_state *src)
{
    *dst = *src;
    smt_map_copy(&dst->map, &src->map);
}

static void smt_state_free(struct smt_state *st)
{
    smt_map_free(&st->map);
}

/**********************************************
 **           Symbolic execution             **
 **********************************************/

/** How paths left the code: at one of the stops, or by return. */
struct smt_exit {
    bool             reached;
    smt_term         reach;
    struct smt_state st;
    smt_term         ret;
};

struct smt_exec {
    struct ir_node  *stops[SMT_MAX_STOPS];
    uint64_t         stops_n;
    /* exits[stops_n] is return. */
    struct smt_exit  exits[SMT_MAX_STOPS + 1];
    /* Some path traps. */
    smt_term         trap;
    uint64_t         paths;
    uint64_t         steps;
};

static void smt_exec_free(struct smt_exec *ex)
{
    for (uint64_t i = 0; i <= ex->stops_n; ++i) {
        smt_state_free(&ex->exits[i].st);
    }
}

static smt_term smt_merge_val(struct smt_ctx *ctx, smt_term pc, smt_term a, smt_term b)
{
    if (!a || !b) {
        return a ? a : b;
    }

    if (strcmp(a, b) == 0) {
        return a;
    }

    return smt_bv(ctx, "(ite %s %s %s)", pc, a, b);
}

/** Path with condition `pc` and state `st` comes to `e`. */
static void smt_exec_merge(struct smt_ctx *ctx, struct smt_exit *e, struct smt_state *st, smt_term pc, smt_term ret)
{
    if (!e->reached) {
        smt_state_copy(&e->st, st);
        e->reach   = pc;
        e->ret     = ret;
        e->reached = 1;
        return;
    }

    struct smt_map merged = {0};

    for (uint64_t i = 0; i < e->st.map.n; ++i) {
        uint64_t sym = e->st.map.sym[i];
        smt_map_set(&merged, sym, smt_merge_val(ctx, pc, smt_state_get(ctx, st, sym), e->st.map.val[i]));
    }

    for (uint64_t i = 0; i < st->map.n; ++i) {
        uint64_t sym = st->map.sym[i];

        if (!smt_map_find(&merged, sym)) {
            smt_map_set(&merged, sym, smt_merge_val(ctx, pc, st->map.val[i], smt_state_get(ctx, &e->st, sym)));
        }
    }

    smt_map_free(&e->st.map);
    e->st.map = merged;
    e->reach  = smt_bool(ctx, "(or %s %s)", pc, e->reach);
    e->ret    = smt_merge_val(ctx, pc, ret, e->ret);
}

static bool smt_sym_modeled(struct smt_ctx *ctx, struct ir_sym *sym)
{
    if (sym->deref || sym->addr_of) {
        smt_unsupported(ctx, "pointer");
        return 0;
    }

    switch (sym->type_info.dt) {
    case D_T_FLOAT:
        smt_unsupported(ctx, "float");
        return 0;
    case D_T_STRUCT:
    case D_T_STRING:
        smt_unsupported(ctx, "aggregate");
        return 0;
    default:
        return 1;
    }
}

static smt_term smt_eval(struct smt_ctx *ctx, struct smt_exec *ex, struct smt_state *st, struct ir_node *ir, smt_term pc);

static smt_term smt_eval_bin(struct smt_ctx *ctx, struct smt_exec *ex, struct smt_state *st, struct ir_bin *bin, smt_term pc)
{
    smt_term l = smt_eval(ctx, ex, st, bin->lhs, pc);
    smt_term r = smt_eval(ctx, ex, st, bin->rhs, pc);
    smt_term z = "#x00000000";

    if (!l || !r) {
        return NULL;
    }

    switch (bin->op) {
    case TOK_PLUS:    return smt_bv(ctx, "(bvadd %s %s)", l, r);
    case TOK_MINUS:   return smt_bv(ctx, "(bvsub %s %s)", l, r);
    case TOK_STAR:    return smt_bv(ctx, "(bvmul %s %s)", l, r);
    case TOK_BIT_AND: return smt_bv(ctx, "(bvand %s %s)", l, r);
    case TOK_BIT_OR:  return smt_bv(ctx, "(bvor %s %s)", l, r);
    case TOK_XOR:     return smt_bv(ctx, "(bvxor %s %s)", l, r);
    /* The target takes the shift amount modulo 32. */
    case TOK_SHL:     return smt_bv(ctx, "(bvshl %s (bvand %s #x0000001f))", l, r);
    case TOK_SHR:     return smt_bv(ctx, "(bvashr %s (bvand %s #x0000001f))", l, r);
    case TOK_EQ:      return smt_bv(ctx, "(ite (= %s %s) #x00000001 %s)", l, r, z);
    case TOK_NEQ:     return smt_bv(ctx, "(ite (= %s %s) %s #x00000001)", l, r, z);
    case TOK_LT:      return smt_bv(ctx, "(ite (bvslt %s %s) #x00000001 %s)", l, r, z);
    case TOK_LE:      return smt_bv(ctx, "(ite (bvsle %s %s) #x00000001 %s)", l, r, z);
    case TOK_GT:      return smt_bv(ctx, "(ite (bvsgt %s %s) #x00000001 %s)", l, r, z);
    case TOK_GE:      return smt_bv(ctx, "(ite (bvsge %s %s) #x00000001 %s)", l, r, z);
    case TOK_AND:     return smt_bv(ctx, "(ite (and (distinct %s %s) (distinct %s %s)) #x00000001 %s)", l, z, r, z, z);
    case TOK_OR:      return smt_bv(ctx, "(ite (or (distinct %s %s) (distinct %s %s)) #x00000001 %s)", l, z, r, z, z);
    case TOK_SLASH:
    case TOK_MOD: {
        smt_term trap = smt_bool(ctx, "(and %s (or (= %s %s) (and (= %s #x80000000) (= %s #xffffffff))))", pc, r, z, l, r);

        ex->trap = smt_bool(ctx, "(or %s %s)", ex->trap, trap);

        return bin->op == TOK_SLASH
            ? smt_bv(ctx, "(bvsdiv %s %s)", l, r)
            : smt_bv(ctx, "(bvsrem %s %s)", l, r);
    }
    default:
        smt_unsupported(ctx, smt_fmt(ctx, "operator %d", bin->op));
        return NULL;
    }
}

static smt_term smt_eval(struct smt_ctx *ctx, struct smt_exec *ex, struct smt_state *st, struct ir_node *ir, smt_term pc)
{
    switch (ir->type) {
    case IR_IMM: {
        struct ir_imm *imm = ir->ir;

        switch (imm->type) {
        case IMM_INT:  return smt_imm(ctx, (uint32_t) imm->imm.__int);
        case IMM_BOOL: return smt_imm(ctx, imm->imm.__bool);
        case IMM_CHAR: return smt_imm(ctx, (uint32_t) (int32_t) imm->imm.__char);
        default:
            smt_unsupported(ctx, "float");
            return NULL;
        }
    }
    case IR_SYM: {
        struct ir_sym *sym = ir->ir;

        if (!smt_sym_modeled(ctx, sym)) {
            return NULL;
        }

        return smt_state_get(ctx, st, sym->idx);
    }
    case IR_BIN:
        return smt_eval_bin(ctx, ex, st, ir->ir, pc);
    default:
        smt_unsupported(ctx, smt_fmt(ctx, "IR node %d", ir->type));
        return NULL;
    }
}

static void smt_exec_path(struct smt_ctx *ctx, struct smt_exec *ex, struct ir_node *it, struct smt_state *st, smt_term pc)
{
    while (!ctx->unsupported) {
        if (!it) {
            smt_unsupported(ctx, "control falls off the code");
            return;
        }

        if (++ex->steps > SMT_MAX_STEPS) {
            smt_unsupported(ctx, "loop or too long code");
            return;
        }

        for (uint64_t i = 0; i < ex->stops_n; ++i) {
            if (it == ex->stops[i]) {
                smt_exec_merge(ctx, &ex->exits[i], st, pc, NULL);
                return;
            }
        }

        switch (it->type) {
        case IR_PHI:
        case IR_ALLOCA:
        case IR_ALLOCA_ARRAY:
            it = it->next;
            break;
        case IR_STORE: {
            struct ir_store *store = it->ir;

            if (store->idx->type != IR_SYM) {
                smt_unsupported(ctx, "store to memory");
                return;
            }

            struct ir_sym *dst = store->idx->ir;

            if (!smt_sym_modeled(ctx, dst)) {
                return;
            }

            if (store->body->type == IR_FN_CALL) {
                smt_unsupported(ctx, "call");
                return;
            }

            smt_term v = smt_eval(ctx, ex, st, store->body, pc);

            if (!v) {
                return;
            }

            smt_state_set(st, dst->idx, v);
            it = it->next;
            break;
        }
        case IR_JUMP:
            it = ((struct ir_jump *) it->ir)->target;
            break;
        case IR_COND: {
            struct ir_cond *cond = it->ir;
            smt_term        v    = smt_eval(ctx, ex, st, cond->cond, pc);

            if (!v) {
                return;
            }

            if (++ex->paths > SMT_MAX_PATHS) {
                smt_unsupported(ctx, "too many paths");
                return;
            }

            smt_term         taken = smt_bool(ctx, "(distinct %s #x00000000)", v);
            struct smt_state fork  = {0};

            smt_state_copy(&fork, st);
            smt_exec_path(ctx, ex, cond->target, &fork, smt_bool(ctx, "(and %s %s)", pc, taken));
            smt_state_free(&fork);

            pc = smt_bool(ctx, "(and %s (not %s))", pc, taken);
            it = it->next;
            break;
        }
        case IR_RET: {
            struct ir_ret *ret = it->ir;
            smt_term       v   = NULL;

            if (!ret->is_void && ret->body) {
                v = smt_eval(ctx, ex, st, ret->body, pc);

                if (!v) {
                    return;
                }
            }

            smt_exec_merge(ctx, &ex->exits[ex->stops_n], st, pc, v);
            return;
        }
        case IR_FN_CALL:
            smt_unsupported(ctx, "call");
            return;
        default:
            smt_unsupported(ctx, smt_fmt(ctx, "IR node %d", it->type));
            return;
        }
    }
}

/** Execute from `from` with values `in`, until one of `stops` or
    return. */
static void smt_exec(
    struct smt_ctx          *ctx,
    struct smt_exec         *ex,
    const struct smt_state  *in,
    struct ir_node          *from,
    struct ir_node         **stops,
    uint64_t                 stops_n
) {
    struct smt_state st = {0};

    memset(ex, 0, sizeof (*ex));
    if (stops_n > 0) {
        memcpy(ex->stops, stops, stops_n * sizeof (*stops));
    }

    ex->stops_n = stops_n;
    ex->trap    = "false";

    for (uint64_t i = 0; i <= stops_n; ++i) {
        ex->exits[i].st    = smt_state_init(in->in);
        ex->exits[i].reach = "false";
    }

    smt_state_copy(&st, in);
    smt_exec_path(ctx, ex, from, &st, "true");
    smt_state_free(&st);
}

/** Execute region `r`, every path must reach its end. */
static bool smt_exec_region(struct smt_ctx *ctx, struct smt_exec *ex, const struct smt_state *in, struct smt_region r)
{
    struct ir_node *stops[] = { r.to };

    smt_exec(ctx, ex, in, r.from, stops, 1);

    if (ex->exits[1].reached) {
        smt_unsupported(ctx, "return inside of the region");
    }

    if (!ex->exits[0].reached) {
        smt_unsupported(ctx, "end of the region is not reached");
    }

    return !ctx->unsupported;
}

/** Conjunction of v == w for the observed symbols. */
static smt_term smt_same(struct smt_ctx *ctx, struct smt_state *a, struct smt_state *b, const uint64_t *syms, uint64_t n)
{
    smt_term acc = "true";

    for (uint64_t i = 0; i < n; ++i) {
        smt_term va = smt_state_get(ctx, a, syms[i]);
        smt_term vb = smt_state_get(ctx, b, syms[i]);

        acc = smt_bool(ctx, "(and %s (= %s %s))", acc, va, vb);
    }

    return acc;
}

/**********************************************
 **                 Solving                  **
 **********************************************/

/* File name from a proof name: letters and digits, other characters
   become one '_'. */
static void smt_sanitize(char *s)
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

/* What each obligation claims, written at the top of the query. */
static const char *smt_meaning(const char *what)
{
    static const struct {
        const char *what;
        const char *meaning;
    } m[] = {
        { "equiv", "same observed values (or return value) given the same inputs, unless the original traps" },
        { "base",  "loop: invariant holds before the first iteration (j = 0)" },
        { "trip",  "loop: for j <= M, the header enters the body iff j < M" },
        { "step",  "loop: one iteration keeps the invariant (j -> j + 1) and does not trap" },
        { "exit",  "loop: at j = M, the replacement computes the values the loop leaves" },
        { "safe",  "loop: the replacement does not trap" },
    };

    for (uint64_t i = 0; i < sizeof (m) / sizeof (m[0]); ++i) {
        if (strncmp(what, m[i].what, strlen(m[i].what)) == 0) {
            return m[i].meaning;
        }
    }

    return "";
}

static bool smt_write_query(struct smt_ctx *ctx, const char *path, const char *name, const char *what, smt_term goal)
{
    FILE *f = fopen(path, "w");

    if (!f) {
        return 0;
    }

    fflush(ctx->defs);

    fprintf(f, "; proof: %s\n", name);
    fprintf(f, "; check: %s, %s\n", what, smt_meaning(what));
    fprintf(f, "; the negation of the claim is asserted: unsat proves it, sat is a counterexample\n");
    fprintf(f, "(set-logic QF_BV)\n");
    fprintf(f, "(set-option :produce-models true)\n");
    fwrite(ctx->defs_buf, 1, ctx->defs_len, f);
    fprintf(f, "(assert %s)\n", goal);
    fprintf(f, "(check-sat)\n");

    if (ctx->watch_n > 0) {
        fprintf(f, "(get-value (");

        for (uint64_t i = 0; i < ctx->watch_n; ++i) {
            fprintf(f, "%s%s", i ? " " : "", ctx->watch[i].term);
        }

        fprintf(f, "))\n");
    }

    fprintf(f, "(exit)\n");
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
static bool smt_model_value(const char *out, smt_term term, uint32_t *value)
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
        *value = (uint32_t) strtoul(at + 2, NULL, 16);
        return 1;
    }

    if (strncmp(at, "#b", 2) == 0) {
        *value = (uint32_t) strtoul(at + 2, NULL, 2);
        return 1;
    }

    return 0;
}

static void smt_report_model(struct smt_ctx *ctx, const char *out)
{
    FILE *f = smt_out();

    if (!f) {
        return;
    }

    fprintf(f, "[z3]  counterexample:\n");

    for (uint64_t i = 0; i < ctx->watch_n; ++i) {
        uint32_t v = 0;

        if (!smt_model_value(out, ctx->watch[i].term, &v)) {
            continue;
        }

        fprintf(f, "[z3]    %-24s = %d", ctx->watch[i].label, (int32_t) v);

        if ((int32_t) v < 0) {
            fprintf(f, " (unsigned %u)", v);
        }

        fprintf(f, " (0x%08x)\n", v);
    }
}

/** Prove that `goal` (negation of the claim) is unsatisfiable. */
static enum smt_result smt_solve(struct smt_ctx *ctx, const char *name, const char *what, smt_term goal)
{
    char            path[1024] = {0};
    char            base[256] = {0};
    char           *out       = NULL;
    enum smt_result r         = SMT_NO_SOLVER;
    int             tmp_fd    = -1;
    char            tmp[512]  = {0};

    if (smt_dir[0]) {
        snprintf(base, sizeof (base), "%04lu_%s_%s", smt_query_no++, name, what);
        smt_sanitize(base);
        snprintf(path, sizeof (path), "%s/%s.smt2", smt_dir, base);
    } else {
        const char *t = getenv("TMPDIR");

        snprintf(tmp, sizeof (tmp), "%s/fcc_smt_XXXXXX", t && *t ? t : "/tmp");

        if ((tmp_fd = mkstemp(tmp)) < 0) {
            return SMT_NO_SOLVER;
        }

        close(tmp_fd);
        snprintf(path, sizeof (path), "%s.smt2", tmp);
    }

    if (smt_write_query(ctx, path, name, what, goal) && (out = smt_run(path))) {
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
            FILE *f              = NULL;

            snprintf(out_path, sizeof (out_path), "%s/%s.out", smt_dir, base);

            /* Values are asked for in case of sat, otherwise the
               solver complains there is no model. Only the answer
               is kept then. */
            if ((f = fopen(out_path, "w"))) {
                if (r == SMT_REFUTED) {
                    fputs(out, f);
                } else {
                    fprintf(f, "%.*s\n", (int) strcspn(s, "\n"), s);
                }
                fclose(f);
            }
        }
    }

    FILE *f = smt_out();

    if (f) {
        fprintf(f, "[z3] %-40s %-6s %s\n", name, what, smt_result_str(r));

        if (r == SMT_REFUTED) {
            smt_report_model(ctx, out);
        } else if (r == SMT_NO_SOLVER) {
            fprintf(f, "      `%s` failed: %.200s\n", smt_solver_cmd, out ? out : "cannot run");
        }

        if (smt_dir[0] && r != SMT_PROVED) {
            fprintf(f, "      query: %s\n", path);
        }
    }

    if (!smt_dir[0]) {
        unlink(path);
        unlink(tmp);
    }

    free(out);
    return r;
}

/** Worst of two results. */
static enum smt_result smt_worst(enum smt_result a, enum smt_result b)
{
    static const int rank[] = {
        [SMT_PROVED]      = 0,
        [SMT_UNKNOWN]     = 1,
        [SMT_UNSUPPORTED] = 2,
        [SMT_NO_SOLVER]   = 3,
        [SMT_REFUTED]     = 4
    };

    return rank[a] >= rank[b] ? a : b;
}

static enum smt_result smt_finish(struct smt_ctx *ctx, const char *name, enum smt_result r)
{
    if (ctx->unsupported) {
        FILE *f = smt_out();

        if (f) {
            fprintf(f, "[z3] %-40s %-6s unsupported: %s\n", name, "", ctx->unsupported);
        }

        r = SMT_UNSUPPORTED;
    }

    switch (r) {
    case SMT_PROVED:      ++smt_stats.proved;      break;
    case SMT_REFUTED:     ++smt_stats.refuted;     break;
    case SMT_UNKNOWN:     ++smt_stats.unknown;     break;
    case SMT_UNSUPPORTED: ++smt_stats.unsupported; break;
    case SMT_NO_SOLVER:   ++smt_stats.no_solver;   break;
    }

    smt_ctx_free(ctx);

    if (r == SMT_REFUTED && smt_strict_mode) {
        fprintf(stderr, "[z3] %s: miscompilation found, aborting\n", name);
        abort();
    }

    return r;
}

/**********************************************
 **              Proof shapes                **
 **********************************************/

enum smt_result smt_verify_region_equiv(const struct smt_region_spec *spec)
{
    struct smt_ctx   ctx = {0};
    struct smt_input in  = { .prefix = "in" };
    struct smt_exec  a   = {0};
    struct smt_exec  b   = {0};
    enum smt_result  r   = SMT_PROVED;

    smt_ctx_init(&ctx);

    struct smt_state s0 = smt_state_init(&in);

    smt_side(&ctx, "ORIGINAL");
    bool a_ok = smt_exec_region(&ctx, &a, &s0, spec->a);
    smt_side(&ctx, "OPTIMIZED");
    bool b_ok = smt_exec_region(&ctx, &b, &s0, spec->b);

    if (a_ok && b_ok) {
        smt_term same = smt_same(&ctx, &a.exits[0].st, &b.exits[0].st, spec->observed, spec->observed_count);
        smt_term goal = smt_fmt(&ctx, "(and (not %s) (or %s (not %s)))", a.trap, b.trap, same);

        r = smt_solve(&ctx, spec->name, "equiv", goal);
    }

    smt_exec_free(&a);
    smt_exec_free(&b);
    smt_map_free(&in.map);

    return smt_finish(&ctx, spec->name, r);
}

enum smt_result smt_verify_fn_equiv(const char *name, struct ir_fn_decl *before, struct ir_fn_decl *after)
{
    struct smt_ctx   ctx = {0};
    struct smt_input in  = { .prefix = "in" };
    struct smt_exec  a   = {0};
    struct smt_exec  b   = {0};
    enum smt_result  r   = SMT_PROVED;

    smt_ctx_init(&ctx);

    struct smt_state s0 = smt_state_init(&in);

    smt_side(&ctx, "ORIGINAL");
    smt_exec(&ctx, &a, &s0, before->body, NULL, 0);

    smt_side(&ctx, "OPTIMIZED");
    smt_exec(&ctx, &b, &s0, after->body, NULL, 0);

    if (!ctx.unsupported && (!a.exits[0].reached || !b.exits[0].reached)) {
        smt_unsupported(&ctx, "no return");
    }

    if (!ctx.unsupported) {
        smt_term ra   = a.exits[0].ret;
        smt_term rb   = b.exits[0].ret;
        smt_term diff = ra && rb ? smt_fmt(&ctx, "(not (= %s %s))", ra, rb) : "false";
        smt_term goal = smt_fmt(&ctx, "(and (not %s) (or %s %s))", a.trap, b.trap, diff);

        if (ra && rb) {
            smt_watch(&ctx, "returned (before)", ra);
            smt_watch(&ctx, "returned (after)",  rb);
        }

        r = smt_solve(&ctx, name, "equiv", goal);
    }

    smt_exec_free(&a);
    smt_exec_free(&b);
    smt_map_free(&in.map);

    return smt_finish(&ctx, name, r);
}

/** Symbols stored to in [from, to], following the list. */
static void smt_writes(struct smt_ctx *ctx, struct smt_state *x, struct ir_node *from, struct ir_node *to)
{
    for (struct ir_node *it = from; it; it = it->next) {
        if (it->type == IR_STORE) {
            struct ir_store *store = it->ir;

            if (store->idx->type == IR_SYM) {
                uint64_t sym = ((struct ir_sym *) store->idx->ir)->idx;

                if (!smt_map_find(&x->map, sym)) {
                    smt_map_set(&x->map, sym, smt_const(ctx, smt_fmt(ctx, "x_t%lu", sym),
                                                             smt_fmt(ctx, "t%lu (iteration j)", sym)));
                }
            }
        }

        if (it == to) {
            break;
        }
    }
}

/** Values of `summary` for `count` iterations. */
static bool smt_summary(struct smt_ctx *ctx, const struct smt_loop_spec *spec, struct smt_state *entry, smt_term count, struct smt_exec *ex)
{
    struct smt_state st = {0};

    smt_state_copy(&st, entry);
    smt_state_set(&st, spec->summary_count, count);
    st.pinned = 1;
    st.pin    = spec->summary_count;

    bool ok = smt_exec_region(ctx, ex, &st, spec->summary);

    smt_state_free(&st);
    return ok;
}

enum smt_result smt_verify_loop(const struct smt_loop_spec *spec)
{
    struct smt_ctx   ctx       = {0};
    struct smt_input in        = { .prefix = "in" };
    struct smt_exec  h0        = {0};
    struct smt_exec  repl      = {0};
    struct smt_exec  sum[4]    = {0};
    struct smt_exec  hx        = {0};
    struct smt_exec  bx        = {0};
    struct smt_state x         = {0};
    struct ir_node  *hstops[2] = { spec->body, spec->exit };
    struct ir_node  *bstops[2] = { spec->latch, spec->exit };
    enum smt_result  r         = SMT_PROVED;

    smt_ctx_init(&ctx);

    struct smt_state s0 = smt_state_init(&in);

    /* First check of the condition. G: the loop is entered. */
    smt_exec(&ctx, &h0, &s0, spec->header, hstops, 2);

    if (!ctx.unsupported && !h0.exits[0].reached) {
        smt_unsupported(&ctx, "loop body is never entered");
    }

    if (ctx.unsupported) {
        goto out;
    }

    smt_term g = h0.exits[0].reach;

    for (uint64_t k = 0; k < spec->pre_count; ++k) {
        smt_term v = smt_state_get(&ctx, &s0, spec->pre[k].sym);
        g = smt_bool(&ctx, "(and %s (= %s #x%08x))", g, v, spec->pre[k].value);
    }

    struct smt_state *entry = &h0.exits[0].st;

    /* Transformed code. */
    if (!smt_exec_region(&ctx, &repl, entry, spec->repl)) {
        goto out;
    }

    smt_term m = spec->trip_imm
        ? smt_imm(&ctx, spec->trip)
        : smt_state_get(&ctx, &repl.exits[0].st, spec->trip_sym);
    smt_term j  = smt_const(&ctx, "j", "j (iteration)");
    smt_term j1 = smt_bv(&ctx, "(bvadd j #x00000001)");

    smt_watch(&ctx, "M (iterations)", m);

    /* Invariant at 0, j, j + 1 and M. */
    smt_term counts[4] = { "#x00000000", j, j1, m };

    for (int k = 0; k < 4; ++k) {
        if (!smt_summary(&ctx, spec, entry, counts[k], &sum[k])) {
            goto out;
        }
    }

    /* Values at the header after j iterations: the loop changes only
       what it stores to, the rest is as on entry. */
    x = smt_state_init(&in);
    smt_writes(&ctx, &x, spec->header, spec->latch);

    /* One more iteration. */
    smt_exec(&ctx, &hx, &x, spec->header, hstops, 2);

    if (ctx.unsupported) {
        goto out;
    }

    if (!hx.exits[1].reached) {
        smt_unsupported(&ctx, "loop never exits");
        goto out;
    }

    smt_term enter = hx.exits[0].reach;

    smt_exec(&ctx, &bx, &hx.exits[0].st, spec->body, bstops, 2);

    if (ctx.unsupported) {
        goto out;
    }

    const uint64_t *obs  = spec->observed;
    uint64_t        nobs = spec->observed_count;

    smt_term inv0  = smt_same(&ctx, &s0, &sum[0].exits[0].st, obs, nobs);
    smt_term invj  = smt_same(&ctx, &x,  &sum[1].exits[0].st, obs, nobs);
    smt_term invj1 = smt_same(&ctx, &bx.exits[0].st, &sum[2].exits[0].st, obs, nobs);
    smt_term invm  = smt_same(&ctx, &x,  &sum[3].exits[0].st, obs, nobs);
    smt_term done  = smt_same(&ctx, &repl.exits[0].st, &hx.exits[1].st, obs, nobs);
    smt_term trap  = smt_bool(&ctx, "(or %s %s)", hx.trap, bx.trap);
    smt_term latch = bx.exits[0].reach;

    smt_term step = smt_fmt(&ctx, "(and %s %s (bvult j %s) %s (not (and %s (not %s) %s)))", g, invj, m, enter, latch, trap, invj1);

    FILE *f = smt_out();
    if (f) {
        fprintf(f, "\n");
        fprintf(f, "[z3] --- Dump -------------------------------------------------------\n");
    }

    r = smt_worst(r, smt_solve(&ctx, spec->name, "base", smt_fmt(&ctx, "(and %s (not %s))", g, inv0)));
    r = smt_worst(r, smt_solve(&ctx, spec->name, "trip", smt_fmt(&ctx, "(and %s %s (bvule j %s) (not (= %s (bvult j %s))))", g, invj, m, enter, m)));

    if (spec->split > 1) {
        for (uint32_t k = 0; k < spec->split; ++k) {
            smt_term what = smt_fmt(&ctx, "step%u", k);
            smt_term goal = smt_fmt(&ctx, "(and %s (= (bvurem j #x%08x) #x%08x))", step, spec->split, k);

            r = smt_worst(r, smt_solve(&ctx, spec->name, what, goal));
        }
    } else {
        r = smt_worst(r, smt_solve(&ctx, spec->name, "step", step));
    }

    r = smt_worst(r, smt_solve(&ctx, spec->name, "exit", smt_fmt(&ctx, "(and %s %s (not %s) (not %s))", g, invm, enter, done)));
    r = smt_worst(r, smt_solve(&ctx, spec->name, "safe", smt_fmt(&ctx, "(and %s %s)", g, repl.trap)));

    if (f) {
        fprintf(f, "[z3] --- %s%s%s ----------------------------------------------------\n",
                r == SMT_REFUTED ? color_red : color_green,
                r == SMT_REFUTED ? "Failure" : "Success",
                color_end
        );
    }

out:
    smt_exec_free(&h0);
    smt_exec_free(&repl);
    smt_exec_free(&hx);
    smt_exec_free(&bx);

    for (int k = 0; k < 4; ++k) {
        smt_exec_free(&sum[k]);
    }

    smt_state_free(&x);
    smt_map_free(&in.map);

    return smt_finish(&ctx, spec->name, r);
}
