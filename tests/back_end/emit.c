/* emit.c - Tests for the native code generator.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "back_end/tools.h"
#include "back_end/back_end.h"
#include "back_end/emit.h"
#include "front_end/ast/ast_dump.h"
#include "front_end/sema/sema.h"
#include "middle_end/ir/gen.h"
#include "middle_end/ir/ir.h"
#include "middle_end/opt/opt.h"
#include "util/io.h"
#include "utils/test_utils.h"

void *diag_error_memstream = NULL;
void *diag_warn_memstream = NULL;

char current_output_dir[128];

void configure_ast(bool simple)
{
    struct ast_dump_config ast_config = {
        .omit_pos = simple,
        .colored  = 1
    };
    ast_dump_set_config(&ast_config);
}

static int32_t run_executable(const char *elf_path)
{
    char  cmd[512] = {0};
    FILE *proc     = NULL;
    union {
        uint8_t bytes[4];
        int32_t value;
    } ret = {0};
    size_t got = 0;
    int    rc  = 0;

    snprintf(
        cmd, sizeof (cmd) - 1,
        "timeout %d %s %s", __target_exec_timeout, __back_end_tool_exec, elf_path
    );

    proc = popen(cmd, "r");
    if (!proc) {
        weak_fatal_error("Cannot run `%s`", cmd);
    }

    got = fread(ret.bytes, 1, sizeof (ret.bytes), proc);
    rc  = pclose(proc);

    if (rc != 0)
        weak_fatal_error("`%s` terminated with %d", cmd, rc);

    if (got != sizeof (ret.bytes))
        weak_fatal_error(
            "`%s` produced %zu bytes of output, 4 expected",
            cmd, got
        );

    return ret.value;
}

struct ir_unit gen_ir_no_frontend_analysis(const char *filename)
{
    struct ast_node *ast = gen_ast(filename);
    sema_type(&ast);
    return ir_gen(ast);
}

/* Manual run: qemu-riscv64-static build/outputs/gen/fib.c.elf | od -An -td4 */
void __gen_test(const char *path, const char *filename, FILE *out_stream)
{
    char elf_path[256] = {0};
    snprintf(
        elf_path, sizeof (elf_path) - 1,
        "%s/%s.elf", current_output_dir, filename
    );

    struct codegen_output output = {0};
    back_end_init(&output);

    struct ir_unit ir = gen_ir_no_frontend_analysis(path);
    ir_type_pass(&ir);
    ir_cfg_build(&ir);
    ir_opt(&ir);
    back_end_gen(&ir);
    ir_unit_cleanup(&ir);

    back_end_emit(&output, elf_path);

    if (chmod(elf_path, 0755) < 0)
        weak_fatal_errno("chmod()");

    /* char buf[8192 * 16];
    system_read(buf, "%s -D --section=.text %s", __back_end_tool_objdump, elf_path);
    fputs(buf, stdout); */

    int return_code = run_executable(elf_path);
    /* printf("Returned code: %d\n", return_code); */
    fprintf(out_stream, "%d\n", return_code);
}

int gen_test(const char *path, const char *filename)
{
    return compare_with_comment(path, filename, __gen_test);
}

int main()
{
    cfg_dir("emit", current_output_dir);
    configure_ast(/*simple=*/0);

    return do_on_each_file("eval", gen_test);
}
