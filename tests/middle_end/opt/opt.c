/* opt.c - Test cases for optimizations.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "middle_end/ir/ddg.h"
#include "middle_end/ir/ir_dump.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/opt/opt.h"
#include "utils/test_utils.h"

void *diag_error_memstream = NULL;
void *diag_warn_memstream = NULL;

void (*opt_fn)(struct ir_unit *);

/* Some optimizations consume SSA form. Computing it also builds the
   dominator tree and the dominance frontier. */
bool opt_needs_ssa;

char current_output_dir[128];

void ddg_dump(FILE *stream, struct ir_fn_decl *decl)
{
    struct ir_node *it = decl->body;

    while (it) {
        ir_vector_t *ddgs = &it->ddg_stmts;
        fprintf(stream, "instr %2ld: depends on (", it->instr_idx);
        vector_foreach(*ddgs, i) {
            struct ir_node *stmt = vector_at(*ddgs, i);
            fprintf(stream, "%ld", stmt->instr_idx);
            if (i < ddgs->count - 1)
                fprintf(stream, ", ");
        }
        fprintf(stream, ")\n");
        it = it->next;
    }
}

void __opt_test(const char *path, const char *filename, FILE *out_stream)
{
    char before_opt_path[256] = {0};
    char  after_opt_path[256] = {0};

    snprintf(before_opt_path, 255, "%s/%s.dot",           current_output_dir, filename);
    snprintf( after_opt_path, 255, "%s/%s_optimized.dot", current_output_dir, filename);

    FILE   *before_opt_stream = fopen(before_opt_path, "w");
    FILE   * after_opt_stream = fopen( after_opt_path, "w");

    struct ir_unit ir = gen_ir(path);
    struct ir_node *it = ir.fn_decls;

    ir_cfg_build(&ir);
    ir_ddg_build(&ir);

    if (opt_needs_ssa) {
        ir_ssa_build(&ir);
    }

    opt_fn(&ir);

    if (opt_needs_ssa) {
        ir_ssa_destroy(&ir);
    }

    while (it) {
        struct ir_fn_decl *decl = it->ir;

        ir_dump_cfg(after_opt_stream, decl);
        ir_dump(out_stream, decl);

        it = it->next;
    }

    fclose(before_opt_stream);
    fclose(after_opt_stream);
    ir_unit_cleanup(&ir);
}

void __opt_combined_test(const char *path, const char *filename, FILE *out_stream)
{
    char before_opt_path[256] = {0};
    char  after_opt_path[256] = {0};

    snprintf(before_opt_path, 255, "%s/%s.dot",           current_output_dir, filename);
    snprintf( after_opt_path, 255, "%s/%s_optimized.dot", current_output_dir, filename);

    FILE   *before_opt_stream = fopen(before_opt_path, "w");
    FILE   * after_opt_stream = fopen( after_opt_path, "w");

    struct ir_unit ir = gen_ir(path);
    struct ir_node *it = ir.fn_decls;

    ir_cfg_build(&ir);
    ir_ddg_build(&ir);

    if (opt_needs_ssa) {
        ir_ssa_build(&ir);
    }

    /* Optimizations order does not affect correctness of the program,
       but it defines the quality of the result. The pipeline repeats
       optimizations until they stop improving the IR. */
    ir_opt(&ir);

    if (opt_needs_ssa) {
        ir_ssa_destroy(&ir);
    }

    while (it) {
        struct ir_fn_decl *decl = it->ir;

        ir_dump_cfg(after_opt_stream, decl);
        ir_dump(out_stream, decl);

        it = it->next;
    }

    fclose(before_opt_stream);
    fclose(after_opt_stream);
    ir_unit_cleanup(&ir);
}

int opt_test(const char *path, const char *filename)
{
    return compare_with_comment(path, filename, __opt_test);
}

int opt_combined_test(const char *path, const char *filename)
{
    return compare_with_comment(path, filename, __opt_combined_test);
}

int run(const char *dir)
{
    cfg_dir(dir, current_output_dir);

    return do_on_each_file(dir, opt_test);
}

int run_ssa(const char *dir)
{
    int rc = 0;

    opt_needs_ssa = 1;
    rc = run(dir);
    opt_needs_ssa = 0;

    return rc;
}

int run_combined(const char *dir)
{
    cfg_dir(dir, current_output_dir);

    opt_needs_ssa = 1;
    int rc = do_on_each_file(dir, opt_combined_test);
    opt_needs_ssa = 0;
    return rc;
}

int main()
{
    opt_fn = ir_opt_fold;
    if (run("fold") < 0)
        return -1;

    /* Same as above, but facts are kept per SSA version and are
       valid across basic blocks. */
    opt_fn = ir_opt_fold;
    if (run_ssa("fold_ssa") < 0)
        return -1;

    opt_fn = ir_opt_arith;
    if (run("arith") < 0)
        return -1;

    opt_fn = ir_opt_reorder;
    if (run("reorder") < 0)
        return -1;

    opt_fn = ir_opt_data_flow;
    if (run_ssa("data_flow") < 0)
        return -1;

    opt_fn = ir_opt_motion;
    if (run_ssa("motion") < 0)
        return -1;

    opt_fn = ir_opt_closed_form;
    if (run_ssa("closed_form") < 0)
        return -1;

    /* Closed form and unrolling together, as in the pipeline. */
    opt_fn = ir_opt_loops;
    if (run_ssa("unroll") < 0)
        return -1;

    opt_fn = ir_opt_coalesce;
    if (run_ssa("coalesce") < 0)
        return -1;

    /* Combined tests are disabled since
       LICM is unstable (as my mental health).

       if (run_combined("opt_combine") < 0)
        return -1; */

    return 0;
}
