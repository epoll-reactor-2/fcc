/* smt.c - Test cases for translation validation with an SMT solver.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/ddg.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/opt/opt.h"
#include "middle_end/smt/smt.h"
#include "utils/test_utils.h"
#include <stdarg.h>

void *diag_error_memstream = NULL;
void *diag_warn_memstream = NULL;

/**********************************************
 **        IR built by hand                  **
 **********************************************/

static struct ir_node *nodes[256];
static int             nodes_n;

static struct ir_node *keep(struct ir_node *n)
{
    nodes[nodes_n++] = n;
    return n;
}

static void release(void)
{
    for (int i = 0; i < nodes_n; ++i) {
        ir_node_cleanup(nodes[i]);
    }
    nodes_n = 0;
}

static struct ir_node *sym(uint64_t idx) { return ir_sym_init(idx); }
static struct ir_node *imm(int32_t v)    { return ir_imm_int_init((uint64_t) (uint32_t) v); }

static struct ir_node *bin(enum token_type op, struct ir_node *l, struct ir_node *r)
{
    return ir_bin_init(op, l, r);
}

static struct ir_node *ret(uint64_t idx)
{
    return keep(ir_ret_init(sym(idx)));
}

static struct ir_node *store(uint64_t idx, struct ir_node *body)
{
    return keep(ir_store_sym_init(idx, body));
}

static struct ir_node *jump(struct ir_node *target)
{
    struct ir_node *n = keep(ir_jump_init(0));
    ((struct ir_jump *) n->ir)->target = target;
    return n;
}

static struct ir_node *cond(struct ir_node *c, struct ir_node *target)
{
    struct ir_node *n = keep(ir_cond_init(c, 0));
    ((struct ir_cond *) n->ir)->target = target;
    return n;
}

/* Link statements by `next`, NULL terminated. Returns the first. */
static struct ir_node *chain(struct ir_node *first, ...)
{
    va_list         ap;
    struct ir_node *prev = first;
    struct ir_node *it   = NULL;

    va_start(ap, first);
    while ((it = va_arg(ap, struct ir_node *))) {
        prev->next = it;
        it->prev   = prev;
        prev       = it;
    }
    va_end(ap);

    return first;
}

/* int f(int t0, int t2), returned value is compared. */
static enum smt_result verify(struct ir_node *a, struct ir_node *b)
{
    struct ir_node *args = chain(keep(ir_alloca_init(D_T_INT, 0, 0)),
                                 keep(ir_alloca_init(D_T_INT, 0, 2)), NULL);
    struct ir_fn_decl fa     = { .ret_type = D_T_INT, .name = "f", .args = args, .body = a };
    struct ir_fn_decl fb     = { .ret_type = D_T_INT, .name = "f", .args = args, .body = b };
    struct smt_model  before = {0};
    struct smt_model  after  = {0};

    smt_build(&fa, &before);
    smt_build(&fb, &after);

    enum smt_result r = smt_verify(&before, &after);

    smt_free(&before);
    smt_free(&after);
    release();
    return r;
}

void test_mul_shl(void)
{
    struct ir_node *a = chain(store(1, bin(TOK_STAR, sym(0), imm(2))), ret(1), NULL);
    struct ir_node *b = chain(store(1, bin(TOK_SHL,  sym(0), imm(1))), ret(1), NULL);

    ASSERT_EQ(verify(a, b), SMT_PROVED);
}

/* -3 / 2 = -1, -3 >> 1 = -2. */
void test_div_shr(void)
{
    struct ir_node *a = chain(store(1, bin(TOK_SLASH, sym(0), imm(2))), ret(1), NULL);
    struct ir_node *b = chain(store(1, bin(TOK_SHR,   sym(0), imm(1))), ret(1), NULL);

    ASSERT_EQ(verify(a, b), SMT_REFUTED);
}

/* A trapping division may be removed, but not introduced. */
void test_trap(void)
{
    struct ir_node *a = chain(store(1, bin(TOK_SLASH, sym(0), sym(2))), store(1, imm(5)), ret(1), NULL);
    struct ir_node *b = chain(store(1, imm(5)), ret(1), NULL);

    ASSERT_EQ(verify(a, b), SMT_PROVED);

    a = chain(store(1, imm(5)), ret(1), NULL);
    b = chain(store(1, bin(TOK_SLASH, sym(0), sym(2))), store(1, imm(5)), ret(1), NULL);

    ASSERT_EQ(verify(a, b), SMT_REFUTED);
}

/* Branches against branch free code:

       if (x < 0) y = 0 - x; else y = x;
   vs
       s = x >> 31; y = (x ^ s) - s; */
static struct ir_node *abs_branches(void)
{
    struct ir_node *r   = ret(1);
    struct ir_node *neg = store(1, bin(TOK_MINUS, imm(0), sym(0)));

    return chain(cond(bin(TOK_LT, sym(0), imm(0)), neg), store(1, sym(0)), jump(r), neg, r, NULL);
}

void test_abs(void)
{
    struct ir_node *b = chain(store(3, bin(TOK_SHR, sym(0), imm(31))),
                              store(1, bin(TOK_XOR, sym(0), sym(3))),
                              store(1, bin(TOK_MINUS, sym(1), sym(3))), ret(1), NULL);

    ASSERT_EQ(verify(abs_branches(), b), SMT_PROVED);

    /* Wrong if the sign is taken as 0 or 1 instead of 0 or -1. */
    b = chain(store(3, bin(TOK_SHR, sym(0), imm(31))),
              store(3, bin(TOK_BIT_AND, sym(3), imm(1))),
              store(1, bin(TOK_XOR, sym(0), sym(3))),
              store(1, bin(TOK_MINUS, sym(1), sym(3))), ret(1), NULL);

    ASSERT_EQ(verify(abs_branches(), b), SMT_REFUTED);
}

/* r = 0; for (i = 0; i < n; ++i) r += i;    r = t1, i = t3, n = `n` */
static struct ir_node *sum_loop(struct ir_node *n)
{
    struct ir_node *r      = ret(1);
    struct ir_node *body   = store(1, bin(TOK_PLUS, sym(1), sym(3)));
    struct ir_node *header = cond(bin(TOK_LT, sym(3), n), body);

    return chain(store(1, imm(0)), store(3, imm(0)), header, jump(r), body,
                 store(3, bin(TOK_PLUS, sym(3), imm(1))), jump(header), r, NULL);
}

/* r = 0; if (0 < n) r = n * (n - 1) / 2 + fix; */
static struct ir_node *sum_formula(int32_t fix)
{
    struct ir_node *r    = ret(1);
    struct ir_node *body = store(4, bin(TOK_MINUS, sym(2), imm(1)));

    return chain(store(1, imm(0)), cond(bin(TOK_LT, imm(0), sym(2)), body), jump(r), body,
                 store(5, bin(TOK_STAR, sym(2), sym(4))),
                 store(1, bin(TOK_SLASH, sym(5), imm(2))),
                 store(1, bin(TOK_PLUS, sym(1), imm(fix))), r, NULL);
}

void test_loop(void)
{
    /* The number of iterations is not known. */
    ASSERT_EQ(verify(sum_loop(sym(2)), sum_formula(1)), SMT_REFUTED);
    /* The formula overflows for large `n`, which is past the bound:
       this is what SMT_BOUNDED does not promise. */
    ASSERT_EQ(verify(sum_loop(sym(2)), sum_formula(0)), SMT_BOUNDED);

    /* Within the bound every iteration is checked. */
    ASSERT_EQ(verify(sum_loop(imm(5)), chain(store(1, imm(10)), ret(1), NULL)), SMT_PROVED);
    ASSERT_EQ(verify(sum_loop(imm(5)), chain(store(1, imm(11)), ret(1), NULL)), SMT_REFUTED);

    /* No input is within the bound, nothing can be said. */
    ASSERT_EQ(verify(sum_loop(imm(100)), chain(store(1, imm(0)), ret(1), NULL)), SMT_UNKNOWN);

    /* A loop which never ends is not a correct replacement. */
    struct ir_node *a    = chain(store(1, imm(0)), ret(1), NULL);
    struct ir_node *spin = store(1, imm(0));

    chain(spin, jump(spin), ret(1), NULL);
    ASSERT_EQ(verify(a, spin), SMT_REFUTED);
}

/* float f(float t0), t1 = `body`, returned value is compared. */
static enum smt_result verify_float(struct ir_node *x, struct ir_node *y)
{
    struct ir_node *args = chain(keep(ir_alloca_init(D_T_FLOAT, 0, 0)), NULL);
    struct ir_node *a    = chain(keep(ir_alloca_init(D_T_FLOAT, 0, 1)), store(1, x), ret(1), NULL);
    struct ir_node *b    = chain(keep(ir_alloca_init(D_T_FLOAT, 0, 1)), store(1, y), ret(1), NULL);
    struct ir_fn_decl fa     = { .ret_type = D_T_FLOAT, .name = "f", .args = args, .body = a };
    struct ir_fn_decl fb     = { .ret_type = D_T_FLOAT, .name = "f", .args = args, .body = b };
    struct smt_model  before = {0};
    struct smt_model  after  = {0};

    smt_build(&fa, &before);
    smt_build(&fb, &after);

    enum smt_result r = smt_verify(&before, &after);

    smt_free(&before);
    smt_free(&after);
    release();
    return r;
}

static struct ir_node *fimm(float v) { return ir_imm_float_init(v); }

void test_float(void)
{
    ASSERT_EQ(verify_float(bin(TOK_STAR, sym(0), fimm(2.0)), bin(TOK_PLUS, sym(0), sym(0))), SMT_PROVED);
    /* -0.0 + 0.0 is +0.0. */
    ASSERT_EQ(verify_float(bin(TOK_PLUS, sym(0), fimm(0.0)), bin(TOK_STAR, sym(0), fimm(1.0))), SMT_REFUTED);
}

static struct ir_node *call(int32_t arg)
{
    return ir_fn_call_init(strdup("ext"), imm(arg));
}

/* void f(int *p), where p is t0. */
static struct ir_node *set(int32_t v)
{
    struct ir_node *dst = sym(0);

    ((struct ir_sym *) dst->ir)->deref = 1;
    return keep(ir_store_init(dst, imm(v)));
}

static enum smt_result verify_ptr(struct ir_node *a, struct ir_node *b)
{
    struct ir_node *args = chain(keep(ir_alloca_init(D_T_INT, 1, 0)), NULL);
    struct ir_fn_decl fa     = { .ret_type = D_T_INT, .name = "f", .args = args, .body = a };
    struct ir_fn_decl fb     = { .ret_type = D_T_INT, .name = "f", .args = args, .body = b };
    struct smt_model  before = {0};
    struct smt_model  after  = {0};

    smt_build(&fa, &before);
    smt_build(&fb, &after);

    enum smt_result r = smt_verify(&before, &after);

    smt_free(&before);
    smt_free(&after);
    release();
    return r;
}

static struct ir_node *ret_imm(int32_t v) { return keep(ir_ret_init(imm(v))); }

static struct ir_node *ret_deref(void)
{
    struct ir_node *s = sym(0);

    ((struct ir_sym *) s->ir)->deref = 1;
    return keep(ir_ret_init(s));
}

void test_calls(void)
{
    /* The same calls. */
    ASSERT_EQ(verify_ptr(chain(set(1), keep(call(0)), ret_imm(0), NULL),
                         chain(set(1), keep(call(0)), ret_imm(0), NULL)), SMT_PROVED);
    /* Removed, duplicated, another argument. */
    ASSERT_EQ(verify_ptr(chain(keep(call(1)), ret_imm(0), NULL),
                         chain(ret_imm(0), NULL)), SMT_REFUTED);
    ASSERT_EQ(verify_ptr(chain(keep(call(1)), ret_imm(0), NULL),
                         chain(keep(call(1)), keep(call(1)), ret_imm(0), NULL)), SMT_REFUTED);
    ASSERT_EQ(verify_ptr(chain(keep(call(1)), ret_imm(0), NULL),
                         chain(keep(call(2)), ret_imm(0), NULL)), SMT_REFUTED);
    /* Value forwarded across a call. */
    ASSERT_EQ(verify_ptr(chain(set(1), keep(call(0)), ret_deref(), NULL),
                         chain(set(1), keep(call(0)), ret_imm(1), NULL)), SMT_REFUTED);
    /* Store moved past a call. */
    ASSERT_EQ(verify_ptr(chain(set(1), keep(call(0)), ret_imm(0), NULL),
                         chain(keep(call(0)), set(1), ret_imm(0), NULL)), SMT_REFUTED);
}

/* Report of a counterexample shows the inputs. */
void test_report(void)
{
    char  *buf = NULL;
    size_t len = 0;
    FILE  *mem = open_memstream(&buf, &len);

    smt_verify_report_to(mem);
    test_div_shr();
    smt_verify_report_to(getenv("SMT_TEST_REPORT") ? stderr : NULL);
    fclose(mem);

    ASSERT_TRUE(strstr(buf, "refuted") != NULL);
    ASSERT_TRUE(strstr(buf, "counterexample") != NULL);
    ASSERT_TRUE(strstr(buf, "argument 0") != NULL);
    free(buf);
}

/**********************************************
 **        Optimizations of real code        **
 **********************************************/

static struct ir_unit prepare(const char *path)
{
    struct ir_unit ir = gen_ir(path);

    ir_cfg_build(&ir);
    ir_ddg_build(&ir);
    ir_ssa_build(&ir);

    return ir;
}

/* Queries go to outputs/smt/<pass>/<input file>/. Absolute path,
   since the working directory changes for each input directory. */
static char smt_root[512];

static void dump_to(const char *pass_name, const char *filename)
{
    char dir[1024] = {0};
    char stem[256] = {0};

    snprintf(stem, sizeof (stem), "%s", filename);
    if (strrchr(stem, '.')) {
        *strrchr(stem, '.') = '\0';
    }

    snprintf(dir, sizeof (dir), "%s/%s", smt_root, pass_name);
    mkdir(dir, 0755);

    if (*stem) {
        snprintf(dir, sizeof (dir), "%s/%s/%s", smt_root, pass_name, stem);
        mkdir(dir, 0755);
    }

    smt_verify_dump_dir(dir);
}

static struct smt_stats total;

static void      (*pass)(struct ir_unit *);
static bool        pass_needs_ssa;
static const char *pass_name;

/* Every function the pass changes is checked against the original. */
int pass_file(const char *path, const char *filename)
{
    dump_to(pass_name, filename);

    struct ir_unit ir = gen_ir(path);

    ir_cfg_build(&ir);
    ir_ddg_build(&ir);

    if (pass_needs_ssa) {
        ir_ssa_build(&ir);
    }

    smt_verify_stats_reset();
    smt_verify_pass(&ir, pass, pass_name);

    struct smt_stats s = smt_verify_stats();

    total.proved      += s.proved;
    total.bounded     += s.bounded;
    total.unknown     += s.unknown;
    total.unsupported += s.unsupported;

    printf("(%lu proved, %lu bounded, %lu unknown, %lu unsupported) ",
        s.proved, s.bounded, s.unknown, s.unsupported);
    ASSERT_EQ(s.refuted, 0);
    ASSERT_EQ(s.no_solver, 0);

    ir_unit_cleanup(&ir);
    return 0;
}

static int check_pass(const char *dir, const char *name, void (*fn)(struct ir_unit *), bool ssa)
{
    pass           = fn;
    pass_name      = name;
    pass_needs_ssa = ssa;

    return do_on_each_file(dir, pass_file);
}

int main()
{
    if (system("command -v z3 > /dev/null 2>&1") != 0) {
        puts("z3 is not installed, SMT tests skipped");
        return 0;
    }

    /* Queries and answers of the solver are kept in outputs/smt,
       see dump_to(). */
    char cwd[256] = {0};

    ASSERT_TRUE(getcwd(cwd, sizeof (cwd)) != NULL);
    snprintf(smt_root, sizeof (smt_root), "%s/outputs/smt", cwd);
    mkdir("outputs", 0755);
    mkdir(smt_root, 0755);
    dump_to("hand_built", "");

    /* Timeouts are reported as unknown, which is not a failure. */
    smt_verify_solver("z3 -T:2");
    smt_verify_report_to(getenv("SMT_TEST_REPORT") ? stderr : NULL);
    smt_verify_enable(1);
    smt_verify_strict(0);

    test_mul_shl();
    test_div_shr();
    test_trap();
    test_abs();
    test_loop();
    test_float();
    test_calls();
    test_report();
    smt_verify_report_to(getenv("SMT_TEST_REPORT") ? stderr : NULL);

    if (check_pass("closed_form", "closed_form", ir_opt_closed_form, 1) < 0 ||
        check_pass("fold",        "fold",        ir_opt_fold,        0) < 0 ||
        check_pass("arith",       "arith",       ir_opt_arith,       0) < 0 ||
        check_pass("data_flow",   "data_flow",   ir_opt_data_flow,   1) < 0 ||
        check_pass("closed_form", "unroll",      ir_opt_unroll,      1) < 0) {
        return -1;
    }

    printf("total: %lu proved, %lu bounded, %lu unknown, %lu unsupported\n",
        total.proved, total.bounded, total.unknown, total.unsupported);

    /* Inputs without anything to verify. */
    char cmd[640] = {0};
    snprintf(cmd, sizeof (cmd), "find '%s' -type d -empty -delete", smt_root);
    if (system(cmd) != 0) {
        puts("cannot remove empty directories");
    }

    ASSERT_TRUE(total.proved > 0);
    return 0;
}
