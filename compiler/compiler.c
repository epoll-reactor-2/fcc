#include "back_end/back_end.h"
#include "back_end/emit.h"
#include "back_end/eval.h"
#include "back_end/view.h"
#include "front_end/anal/anal.h"
#include "front_end/ast/ast.h"
#include "front_end/ast/ast_dump.h"
#include "front_end/lex/lex.h"
#include "front_end/parse/parse.h"
#include "front_end/pipeline.h"
#include "middle_end/ir/gen.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_bin.h"
#include "middle_end/ir/ir_dump.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/ir/type.h"
#include "middle_end/opt/opt.h"
#include "util/diagnostic.h"
#include "util/lexical.h"
#include <errno.h>
#include <stdio.h>
#include <string.h>

void *diag_error_memstream = NULL;
void *diag_warn_memstream = NULL;

extern FILE *yyin;
extern int yylex();
extern int yylex_destroy();



void tokens_cleanup(tok_array_t *toks)
{
    for (uint64_t i = 0; i < toks->count; ++i) {
        struct token *t = &toks->data[i];
        if (t->data) {
            free(t->data);
        }
    }
    vector_free(*toks);
}


/**********************************************
 **             Generators                   **
 **********************************************/
tok_array_t *gen_tokens(const char *filename)
{
    lex_reset_state();
    lex_init_state();

    if (!yyin) {
        yyin = fopen(filename, "r");
    } else {
        yyin = freopen(filename, "r", yyin);
    }
    if (yyin == NULL) {
        printf("Could not open filename %s: %s\n", filename, strerror(errno));
        exit(1);
    }
    yylex();
    fseek(yyin, 0, SEEK_SET);
    weak_set_source_stream(yyin);

    return lex_consumed_tokens();
}

struct ir_unit gen_ir(const char *filename)
{
    struct ast_node *ast = front_end_pipeline(filename);
    return ir_gen(ast);
}


/**********************************************
 **              Stringify                   **
 **********************************************/
void dump_tokens(tok_array_t *toks)
{
    printf(
        "|             |               |                 \n"
        "| Location    | Type          | Value           \n"
        "|             |               |                 \n"
        "------------------------------------------------\n"
    );
    for (uint64_t i = 0; i < toks->count; ++i) {
        struct token *t = &toks->data[i];
        printf(
            "% 4hd:% 4hd     %-15s %s\n",
            t->line_no,
            t->col_no,
            tok_to_string(t->type),
            t->data ? t->data : ""
        );
    }
}

void dump_ast(struct ast_node *ast)
{
    ast_dump(stdout, ast);
}

void dump_ir(struct ir_unit *ir)
{
    ir_dump_unit(stdout, ir);
}


/**********************************************
 **             Interpreter                  **
 **********************************************/
void opt(struct ir_unit *ir)
{
    ir_cfg_build(ir);
    ir_type_pass(ir);
    ir_opt(ir);
}

#ifdef CONFIG_USE_BACKEND_EVAL
void run_backend(const char *filename, unused const char *output)
{
    struct ir_unit unit = gen_ir(filename);
    opt(&unit);

    int r = eval(&unit);
    printf("Exit with %d\n", r);
}
#endif /* CONFIG_USE_BACKEND_EVAL */

#if defined CONFIG_USE_BACKEND_RISC_V || defined CONFIG_USE_BACKEND_X86_64
void run_backend(const char *filename, const char *elf)
{
    struct codegen_output output = {0};
    back_end_init(&output);
    struct ir_unit ir = gen_ir(filename);
    opt(&ir);
    back_end_gen(&ir);
    ir_unit_cleanup(&ir);
    back_end_emit(&output, elf);
}
#endif /* CONFIG_USE_BACKEND_RISC_V || CONFIG_USE_BACKEND_X86_64 */


void configure_ast(bool simple)
{
    struct ast_dump_config ast_config = {
        .omit_pos = simple,
        .colored  = 1
    };
    ast_dump_set_config(&ast_config);
}

/**********************************************
 **             Driver code                  **
 **********************************************/
void parse_cmdline(int argc, char *argv[])
{
    bool  tokens      = 0;
    bool  ast         = 0;
    bool  ast_simple  = 0;
    bool  ir          = 0;
    bool  read_bin_ir = 0;
    bool  godbolt     = 0;
    int   output_i    = 0;
    int   input_i     = -1;
    char *input       = NULL;
    char *output      = NULL;

    /* This simple algorithm allows us to have
       command line args of type:

         1) <filename> --args...
         2) --args...  <filename> */
    for (int i = 1; i < argc; ++i)
        if      (!strcmp(argv[i], "--dump-tokens"))     tokens      = 1;
        else if (!strcmp(argv[i], "--dump-ast"))        ast         = 1;
        else if (!strcmp(argv[i], "--dump-ast-simple")) ast_simple  = 1;
        else if (!strcmp(argv[i], "--dump-ir"))         ir          = 1;
        else if (!strcmp(argv[i], "--read-ir"))         read_bin_ir = 1;
        else if (!strcmp(argv[i], "--godbolt"))         godbolt     = 1;
        else if (!strcmp(argv[i], "--output"))          output_i    = i + 1;
        else if (!strcmp(argv[i], "--input"))           input_i     = i + 1;

    if (input_i == -1) {
        puts("No input file was given.");
        return;
    }

    input = argv[input_i];
    output = argv[output_i];

    if (tokens) {
        tok_array_t *t = gen_tokens(input);
        dump_tokens(t);
        tokens_cleanup(t);
        exit(0);
    }

    if (ast_simple) {
        ast = 1;
    }

    if (ast) {
        configure_ast(/*simple=*/ast_simple);
        struct ast_node *ast = front_end_pipeline(input);
        dump_ast(ast);
        ast_node_cleanup(ast);
        exit(0);
    }

    if (ir) {
        struct ir_unit unit = gen_ir(input);
        printf("%sRaw IR:%s\n", color_light_yellow, color_end);
        dump_ir(&unit);
        opt(&unit);
        printf("\n%sOptimized IR:%s\n", color_light_yellow, color_end);
        dump_ir(&unit);
        ir_unit_cleanup(&unit);
        exit(0);
    }

#if defined CONFIG_USE_BACKEND_RISC_V || defined CONFIG_USE_BACKEND_X86_64
    if (godbolt) {
        struct ir_unit unit = gen_ir(input);
        opt(&unit);
        back_end_view(&unit, input);
        ir_unit_cleanup(&unit);
        exit(0);
    }
#else
#endif /* CONFIG_USE_BACKEND_X86_64 || CONFIG_USE_BACKEND_RISC_V */

    if (read_bin_ir) {
        struct ir_unit unit = ir_read_binary(input);
        dump_ir(&unit);
        ir_unit_cleanup(&unit);
        exit(0);
    }

    run_backend(input, output);
}

void help();

void configure_diag()
{
    struct diag_config diag_config = {
        .ignore_warns  = 0,
        .show_location = 1
    };
    weak_diag_set_config(&diag_config);
}

int main(int argc, char *argv[])
{
    if (argc < 2) {
        help();
    }

    configure_diag();

    if (!setjmp(weak_fatal_error_buf)) {
        parse_cmdline(argc, argv);
    }
}

void help()
{
    printf(
        "Usage: weak_compiler <options...> | <input-file>\n"
        "\n"
        "\t--dump-tokens\n"
        "\t--dump-ast\n"
        "\t--dump-ast-simple\n"
        "\t--dump-ir\n"
        "\t--read-ir\n"
        "\t--dump-compilation\n"
    );
    exit(0);
}
