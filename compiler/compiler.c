/* compiler.c - Compiler driver.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 *
 * Command line is compatible with GCC, so the compiler can be
 * used as CC of existing build systems:
 *
 *   fcc -c -I include -DNDEBUG -MMD a.c -o a.o
 *   fcc a.o b.o -L. -lfoo -o program
 *
 * Compilation model is the same as of GCC:
 *
 *   - preprocessing is done by system preprocessor (`cpp`, or
 *     $FCC_CPP), which gets -I, -D, -U, -include, -std, -M... options,
 *     and includes prelude.h with builtins of GCC first;
 *   - each translation unit is compiled to relocatable ELF object;
 *   - objects, archives and libraries are linked by system linker
 *     driver (`cc`, or $FCC_LD), which gets -L, -l, -Wl, -shared,
 *     -static... options, so programs use libc as usual.
 *
 * Optimization, warning, debug, code generation (-f, -m) options
 * are accepted and ignored for now.
 *
 * Options of the compiler itself:
 *
 *   --dump-tokens, --dump-ast, --dump-ast-simple, --dump-ir,
 *   --read-ir, --godbolt, --input <file>, --output <file>,
 *   --no-preprocess. Input is preprocessed as for compilation,
 *   -I, -D and -U options are passed to preprocessor. */

#include "back_end/back_end.h"
#include "back_end/emit.h"
#include "back_end/eval.h"
#include "back_end/view.h"
#include "front_end/anal/anal.h"
#include "front_end/ast/ast.h"
#include "front_end/ast/ast_dump.h"
#include "front_end/lex/lex.h"
#include "front_end/parse/asm.h"
#include "front_end/parse/parse.h"
#include "front_end/pipeline.h"
#include "middle_end/ir/gen.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_bin.h"
#include "middle_end/ir/ir_dump.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/ir/type.h"
#include "middle_end/opt/opt.h"
#include "middle_end/smt/smt.h"
#include "util/diagnostic.h"
#include "util/lexical.h"
#include "util/vector.h"
#include <errno.h>
#include <libgen.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

void *diag_error_memstream = NULL;
void *diag_warn_memstream = NULL;

extern FILE *yyin;
extern int yylex();
extern int yylex_destroy();

#define FCC_VERSION       "0.1.0"
#define FCC_MACHINE       "x86_64-linux-gnu"

typedef vector_t(char *) str_vector_t;

static const char *prog = "fcc";
/* Diagnostics are colored only on terminal. */
static bool        tty;
#define COLOR(c)   (tty ? (c) : "")



/**********************************************
 **              Diagnostics                 **
 **********************************************/
noreturn static void fatal(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    fprintf(stderr, "%s: %sfatal error:%s ", prog, COLOR(color_red), COLOR(color_end));
    vfprintf(stderr, fmt, args);
    fputc('\n', stderr);
    va_end(args);
    exit(1);
}

static void error(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    fprintf(stderr, "%s: %serror:%s ", prog, COLOR(color_red), COLOR(color_end));
    vfprintf(stderr, fmt, args);
    fputc('\n', stderr);
    va_end(args);
}

static void warning(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    fprintf(stderr, "%s: %swarning:%s ", prog, COLOR(color_purple), COLOR(color_end));
    vfprintf(stderr, fmt, args);
    fputc('\n', stderr);
    va_end(args);
}



/**********************************************
 **              Options                     **
 **********************************************/
enum mode {
    MODE_LINK,       /* Default. */
    MODE_COMPILE,    /* -c */
    MODE_ASSEMBLE,   /* -S */
    MODE_PREPROCESS  /* -E */
};

enum input_kind {
    INPUT_C,
    INPUT_PREPROCESSED,
    /* Header, which is only preprocessed (-E, -M). */
    INPUT_HEADER,
    /* Assembler source, which is assembled by system assembler:
       .s, and .S, which is preprocessed first. */
    INPUT_ASM,
    INPUT_ASM_CPP,
    /* Object, archive, shared library, -l and linker options,
       which are passed to linker in order of command line. */
    INPUT_LINK
};

struct input {
    enum input_kind  kind;
    char            *path;
    /* Name as given in command line, e.g. `-lfoo`. */
    char            *name;
};

static struct {
    enum mode               mode;
    const char             *output;
    str_vector_t            cpp_args;
    /* Options of assembler, given with -Wa and -Xassembler. */
    str_vector_t            as_args;
    vector_t(struct input)  inputs;
    bool                    verbose;
    /* Standard input is given without -x, which is allowed
       only for -E, as for GCC. */
    bool                    stdin_without_lang;
    /* IR optimizations are run for -O1 and higher, as GCC does. */
    bool                    optimize;
    /* -ffunction-sections, -fdata-sections. */
    bool                    function_sections;
    bool                    data_sections;
    bool                    short_wchar;
    /* Dependency generation (-MD, -MMD) during compilation. */
    bool                    deps;
    bool                    deps_has_file;
    bool                    deps_has_target;
} opts;

/* Files, removed at exit. */
static str_vector_t temp_files;

static void remove_temp_files()
{
    vector_foreach(temp_files, i)
        unlink(vector_at(temp_files, i));
}

static char *make_temp(const char *suffix)
{
    const char *dir = getenv("TMPDIR");
    char        buf[4096];

    snprintf(buf, sizeof (buf), "%s/fcc-XXXXXX%s", dir ? dir : "/tmp", suffix);

    int fd = mkstemps(buf, strlen(suffix));
    if (fd < 0) {
        fatal("cannot create temporary file: %s", strerror(errno));
    }
    close(fd);

    char *path = strdup(buf);
    vector_push_back(temp_files, path);
    return path;
}

static bool has_suffix(const char *s, const char *suffix)
{
    size_t ls = strlen(s);
    size_t lx = strlen(suffix);
    return ls >= lx && !strcmp(s + ls - lx, suffix);
}

static bool starts_with(const char *s, const char *prefix)
{
    return !strncmp(s, prefix, strlen(prefix));
}

static void push_input(enum input_kind kind, const char *path, const char *name)
{
    struct input in = {
        .kind = kind,
        .path = strdup(path),
        .name = strdup(name ? name : path)
    };
    vector_push_back(opts.inputs, in);
}

static void push_cpp(const char *a, const char *b)
{
    vector_push_back(opts.cpp_args, strdup(a));
    if (b) {
        vector_push_back(opts.cpp_args, strdup(b));
    }
}

static enum input_kind kind_of_file(const char *path, const char *lang)
{
    if (lang && !strcmp(lang, "c")) {
        return INPUT_C;
    }
    if (lang && !strcmp(lang, "cpp-output")) {
        return INPUT_PREPROCESSED;
    }
    if (lang && !strcmp(lang, "c-header")) {
        return INPUT_HEADER;
    }
    if (lang && !strcmp(lang, "assembler")) {
        return INPUT_ASM;
    }
    if (lang && !strcmp(lang, "assembler-with-cpp")) {
        return INPUT_ASM_CPP;
    }
    if (lang && !!strcmp(lang, "none")) {
        fatal("language %s not recognized", lang);
    }
    if (has_suffix(path, ".c")) {
        return INPUT_C;
    }
    if (has_suffix(path, ".i")) {
        return INPUT_PREPROCESSED;
    }
    if (has_suffix(path, ".h")) {
        return INPUT_HEADER;
    }
    if (has_suffix(path, ".s")) {
        return INPUT_ASM;
    }
    if (has_suffix(path, ".S") || has_suffix(path, ".sx")) {
        return INPUT_ASM_CPP;
    }
    if (has_suffix(path, ".cc") || has_suffix(path, ".cpp") || has_suffix(path, ".cxx")) {
        fatal("%s: C++ is not supported", path);
    }

    /* Everything else is passed to linker, as GCC does. */
    return INPUT_LINK;
}

/* Option, which value may be joined (-Idir) or separate (-I dir). */
static const char *option_value(int argc, char *argv[], int *i, const char *opt)
{
    const char *arg = argv[*i];
    size_t      len = strlen(opt);

    if (arg[len] != '\0') {
        return arg + len;
    }

    if (*i + 1 >= argc) {
        fatal("missing argument to '%s'", opt);
    }

    return argv[++*i];
}

/* Options, which are accepted and have no effect for now. */
static bool is_ignored_option(const char *arg)
{
    static const char *exact[] = {
        "-w", "-pedantic", "-pedantic-errors", "-pipe", "-ansi"
    };
    static const char *prefixes[] = {
        "-O", "-g", "-f", "-m", "-W", "--param="
    };

    for (size_t i = 0; i < sizeof (exact) / sizeof (*exact); ++i) {
        if (!strcmp(arg, exact[i])) {
            return 1;
        }
    }

    for (size_t i = 0; i < sizeof (prefixes) / sizeof (*prefixes); ++i) {
        if (starts_with(arg, prefixes[i])) {
            return 1;
        }
    }

    return 0;
}

/* Options of the compiler itself, which turn off driver. */
static bool is_dev_option(const char *arg)
{
    static const char *dev[] = {
        "--dump-tokens", "--dump-ast", "--dump-ast-simple", "--dump-ir",
        "--read-ir", "--godbolt", "--input", "--output", "--no-preprocess"
    };

    for (size_t i = 0; i < sizeof (dev) / sizeof (*dev); ++i) {
        if (!strcmp(arg, dev[i])) {
            return 1;
        }
    }

    return 0;
}

/* Input `-`. C source is read by preprocessor itself, so it is
   named `<stdin>` in diagnostics, as by GCC. Preprocessed source
   is read by lexer from file, so it is copied to one. */
static void push_stdin(const char *lang)
{
    enum input_kind kind = lang && !!strcmp(lang, "none") ? kind_of_file("-", lang) : INPUT_C;

    if (!lang || !strcmp(lang, "none")) {
        opts.stdin_without_lang = 1;
    }

    if (kind != INPUT_PREPROCESSED) {
        push_input(kind, "-", "-");
        return;
    }

    char *path = make_temp(".i");
    FILE *out  = fopen(path, "w");
    char  buf[65536];
    size_t n   = 0;

    if (!out) {
        fatal("cannot write %s: %s", path, strerror(errno));
    }
    while ((n = fread(buf, 1, sizeof (buf), stdin)) > 0) {
        if (fwrite(buf, 1, n, out) != n) {
            fatal("cannot write %s: %s", path, strerror(errno));
        }
    }
    fclose(out);

    push_input(INPUT_PREPROCESSED, path, "-");
}

static void help();
static int run(str_vector_t *cmd);

static void parse_options(int argc, char *argv[])
{
    const char *lang = NULL;

    for (int i = 1; i < argc; ++i) {
        const char *arg = argv[i];

        if (!strcmp(arg, "-")) {
            push_stdin(lang);
            continue;
        }

        if (arg[0] != '-') {
            push_input(kind_of_file(arg, lang), arg, NULL);
            continue;
        }

        /* Mode. */
        if (!strcmp(arg, "-c")) { opts.mode = MODE_COMPILE;    continue; }
        if (!strcmp(arg, "-S")) { opts.mode = MODE_ASSEMBLE;   continue; }
        if (!strcmp(arg, "-E")) { opts.mode = MODE_PREPROCESS; continue; }
        if (starts_with(arg, "-o")) {
            opts.output = option_value(argc, argv, &i, "-o");
            continue;
        }

        /* Information. */
        if (!strcmp(arg, "--version")) {
            /* Build systems (Meson) look for the name of the vendor of
               GCC to find out that command line is compatible with it. */
            printf("%s (fcc) %s\n"
                   "Command line is compatible with GCC of Free Software Foundation, Inc.\n",
                   prog, FCC_VERSION);
            exit(0);
        }
        /* Search paths are ones of the linker driver. */
        if (starts_with(arg, "-print-") || starts_with(arg, "--print-")) {
            const char  *ld  = getenv("FCC_LD");
            str_vector_t cmd = {0};
            vector_push_back(cmd, strdup(ld && *ld ? ld : "cc"));
            vector_push_back(cmd, strdup(arg));
            exit(run(&cmd));
        }
        if (!strcmp(arg, "--help")) {
            help();
            exit(0);
        }
        if (!strcmp(arg, "-dumpversion") || !strcmp(arg, "-dumpfullversion")) {
            puts(FCC_VERSION);
            exit(0);
        }
        if (!strcmp(arg, "-dumpmachine")) {
            puts(FCC_MACHINE);
            exit(0);
        }
        if (!strcmp(arg, "-v")) {
            fprintf(stderr, "%s (fcc) %s\nTarget: %s\n", prog, FCC_VERSION, FCC_MACHINE);
            opts.verbose = 1;
            /* Preprocessor prints include directories. */
            push_cpp(arg, NULL);
            continue;
        }

        /* Preprocessor. */
        if (starts_with(arg, "-I") || starts_with(arg, "-D") || starts_with(arg, "-U")) {
            char opt[3] = { arg[0], arg[1], '\0' };
            push_cpp(opt, option_value(argc, argv, &i, opt));
            continue;
        }
        if (!strcmp(arg, "-include") || !strcmp(arg, "-imacros") ||
            !strcmp(arg, "-isystem") || !strcmp(arg, "-iquote") ||
            !strcmp(arg, "-idirafter") || !strcmp(arg, "-iprefix") ||
            !strcmp(arg, "-isysroot")) {
            if (i + 1 >= argc) {
                fatal("missing argument to '%s'", arg);
            }
            push_cpp(arg, argv[++i]);
            continue;
        }
        if (starts_with(arg, "-isystem") || starts_with(arg, "-iquote") || starts_with(arg, "-idirafter")) {
            push_cpp(arg, NULL);
            continue;
        }
        if (starts_with(arg, "-std=") || !strcmp(arg, "-nostdinc") ||
            !strcmp(arg, "-undef") || !strcmp(arg, "-trigraphs") ||
            !strcmp(arg, "-P") || !strcmp(arg, "-C") || !strcmp(arg, "-CC") ||
            !strcmp(arg, "-H") || starts_with(arg, "-d") ||
            starts_with(arg, "--sysroot")) {
            push_cpp(arg, NULL);
            continue;
        }
        if (!strcmp(arg, "-pthread")) {
            push_cpp("-D_REENTRANT", NULL);
            push_input(INPUT_LINK, arg, NULL);
            continue;
        }
        /* `cpp` is a driver too: it knows, that -MD in this form has
           argument, `-Wp,-MD,file`, so options are passed as is. */
        if (starts_with(arg, "-Wp,")) {
            push_cpp(arg, NULL);
            continue;
        }
        if (!strcmp(arg, "-Xpreprocessor")) {
            if (i + 1 >= argc) {
                fatal("missing argument to '%s'", arg);
            }
            push_cpp(arg, argv[++i]);
            continue;
        }

        /* Dependencies are generated by preprocessor. */
        if (!strcmp(arg, "-M") || !strcmp(arg, "-MM")) {
            push_cpp(arg, NULL);
            opts.mode = MODE_PREPROCESS;
            continue;
        }
        if (!strcmp(arg, "-MD") || !strcmp(arg, "-MMD")) {
            push_cpp(arg, NULL);
            opts.deps = 1;
            continue;
        }
        if (!strcmp(arg, "-MP") || !strcmp(arg, "-MG")) {
            push_cpp(arg, NULL);
            continue;
        }
        if (starts_with(arg, "-MF") || starts_with(arg, "-MT") || starts_with(arg, "-MQ")) {
            char opt[4] = { arg[0], arg[1], arg[2], '\0' };
            push_cpp(opt, option_value(argc, argv, &i, opt));
            if (opt[2] == 'F') {
                opts.deps_has_file = 1;
            } else {
                opts.deps_has_target = 1;
            }
            continue;
        }

        /* Linker. */
        if (starts_with(arg, "-L") || starts_with(arg, "-l")) {
            char opt[3] = { arg[0], arg[1], '\0' };
            char joined[4096];
            snprintf(joined, sizeof (joined), "%s%s", opt, option_value(argc, argv, &i, opt));
            push_input(INPUT_LINK, joined, NULL);
            continue;
        }
        if (!strcmp(arg, "-Xlinker") || !strcmp(arg, "-T") ||
            !strcmp(arg, "-u") || !strcmp(arg, "-z")) {
            if (i + 1 >= argc) {
                fatal("missing argument to '%s'", arg);
            }
            push_input(INPUT_LINK, arg, NULL);
            push_input(INPUT_LINK, argv[++i], NULL);
            continue;
        }
        if (starts_with(arg, "-Wl,") || !strcmp(arg, "-shared") ||
            !strcmp(arg, "-static") || !strcmp(arg, "-rdynamic") ||
            !strcmp(arg, "-s") || !strcmp(arg, "-pie") || !strcmp(arg, "-no-pie") ||
            !strcmp(arg, "-static-pie") || !strcmp(arg, "-nostdlib") ||
            !strcmp(arg, "-nostartfiles") || !strcmp(arg, "-nodefaultlibs") ||
            !strcmp(arg, "-static-libgcc") || !strcmp(arg, "-shared-libgcc")) {
            push_input(INPUT_LINK, arg, NULL);
            continue;
        }
        if (starts_with(arg, "-Wa,")) {
            char *list = strdup(arg + 4);
            for (char *a = strtok(list, ","); a; a = strtok(NULL, ",")) {
                vector_push_back(opts.as_args, strdup(a));
            }
            free(list);
            continue;
        }
        if (!strcmp(arg, "-Xassembler")) {
            if (i + 1 >= argc)
                fatal("missing argument to '%s'", arg);
            vector_push_back(opts.as_args, strdup(argv[++i]));
            continue;
        }
        if (!strcmp(arg, "--param")) {
            if (i + 1 >= argc) {
                fatal("missing argument to '%s'", arg);
            }
            ++i;
            continue;
        }

        /* Language of following inputs. */
        if (starts_with(arg, "-x")) {
            lang = option_value(argc, argv, &i, "-x");
            continue;
        }

        /* -O0 (default) disables optimizations, -O, -O1, -O2,
           -O3, -Os, -Ofast, -Og enable all of them. */
        if (starts_with(arg, "-O")) {
            opts.optimize = strcmp(arg, "-O0") != 0;
            continue;
        }

        if (!strcmp(arg, "-ffunction-sections") || !strcmp(arg, "-fno-function-sections")) {
            opts.function_sections = !strcmp(arg, "-ffunction-sections");
            continue;
        }
        if (!strcmp(arg, "-fdata-sections") || !strcmp(arg, "-fno-data-sections")) {
            opts.data_sections = !strcmp(arg, "-fdata-sections");
            continue;
        }

        /* Type of wchar_t is known by preprocessor too. */
        if (!strcmp(arg, "-fshort-wchar") || !strcmp(arg, "-fno-short-wchar")) {
            opts.short_wchar = !strcmp(arg, "-fshort-wchar");
            vector_push_back(opts.cpp_args, strdup(arg));
            continue;
        }

        if (is_ignored_option(arg)) {
            continue;
        }

        warning("unrecognized command-line option '%s'", arg);
    }
}



/**********************************************
 **            Preprocessing                 **
 **********************************************/
static int run(str_vector_t *cmd)
{
    if (opts.verbose) {
        vector_foreach(*cmd, i) {
            fprintf(stderr, "%s%s", i ? " " : " ", vector_at(*cmd, i));
        }
        fputc('\n', stderr);
    }

    vector_push_back(*cmd, NULL);

    pid_t pid = fork();
    if (pid < 0) {
        fatal("fork(): %s", strerror(errno));
    }

    if (pid == 0) {
        execvp(vector_at(*cmd, 0), cmd->data);
        fprintf(stderr, "%s: fatal error: cannot execute '%s': %s\n",
            prog, vector_at(*cmd, 0), strerror(errno));
        _exit(127);
    }

    int status = 0;
    if (waitpid(pid, &status, 0) < 0) {
        fatal("waitpid(): %s", strerror(errno));
    }

    vector_pop_back(*cmd);

    return WIFEXITED(status) ? WEXITSTATUS(status) : 1;
}

/* Output file of compilation step: -o, or the input name
   in current directory with another suffix. */
static char *output_name(const char *input, const char *suffix)
{
    if (opts.output) {
        return strdup(opts.output);
    }

    char *copy = strdup(input);
    char *base = basename(copy);
    char *dot  = strrchr(base, '.');
    char  buf[4096];

    if (dot) {
        *dot = '\0';
    }

    snprintf(buf, sizeof (buf), "%s%s", base, suffix);
    free(copy);
    return strdup(buf);
}


/* This function is extremely stupid. */
static const char *prelude_file()
{
    static char path[4096 + 64];
    const char *env = getenv("FCC_PRELUDE");
    char        exe[4096];
    ssize_t     n = 0;

    if (env && *env) {
        return env;
    }
    if (path[0]) {
        return path;
    }

    n = readlink("/proc/self/exe", exe, sizeof (exe) - 1);
    if (n <= 0) {
        fatal("cannot find compiler executable: %s", strerror(errno));
    }
    exe[n] = '\0';
    *strrchr(exe, '/') = '\0';

    snprintf(path, sizeof (path), "%s/../../compiler/prelude.h", exe);
    if (access(path, R_OK) != 0) {
        fatal("cannot read prelude `%s`: %s", path, strerror(errno));
    }
    return path;
}

/* Run preprocessor on `input`. Result is written to `output`,
   or stdout if it is NULL. `object` is the object file, which
   is made from input, for dependency rules. */
static void preprocess(enum input_kind kind, const char *input, const char *output, const char *object)
{
    str_vector_t cmd = {0};
    const char  *cpp = getenv("FCC_CPP");
    char         dep_file[4096];

    vector_push_back(cmd, strdup(cpp && *cpp ? cpp : "cpp"));
    /* Compiler identification. fcc is GNU C compatible, __GNUC__
       and friends of system preprocessor are kept, so headers use
       __attribute__, __extension__, __asm__ labels, etc. */
    static const char *predefined[] = {
        "-D__FCC__=1",
        "-D__STDC_NO_ATOMICS__=1",
        "-D__STDC_NO_COMPLEX__=1",
        "-D__STDC_NO_THREADS__=1",
        "-D__STDC_NO_VLA__=1",
        /* System preprocessor advertises features of GCC, which
           fcc does not have: 128-bit integers, vector extensions,
           asm flag outputs. __atomic and __sync builtins are in
           prelude, they call libatomic. */
        "-U__SIZEOF_INT128__",
        "-U__GCC_ASM_FLAG_OUTPUTS__",
        "-U__HAVE_SPECULATION_SAFE_VALUE",
        "-U__GCC_HAVE_DWARF2_CFI_ASM",
        "-U__SEG_FS",
        "-U__SEG_GS",
        "-U__CET__",
        "-U__SSP_STRONG__",
        "-U__OPTIMIZE__",
        "-U__MMX__",
        "-U__MMX_WITH_SSE__",
        "-U__SSE__",
        "-U__SSE2__",
        "-U__SSE_MATH__",
        "-U__SSE2_MATH__",
        "-U__FXSR__"
    };
    for (size_t i = 0; i < sizeof (predefined) / sizeof (*predefined); ++i) {
        vector_push_back(cmd, strdup(predefined[i]));
    }

    /* Preprocessed output is for user, not for fcc.
       Prelude goes before files of -include options, which may
       include system headers. */
    if (opts.mode != MODE_PREPROCESS && kind != INPUT_ASM_CPP) {
        vector_push_back(cmd, strdup("-include"));
        vector_push_back(cmd, strdup(prelude_file()));
    }

    vector_foreach(opts.cpp_args, i) {
        vector_push_back(cmd, strdup(vector_at(opts.cpp_args, i)));
    }

    /* -MD writes dependencies next to the object file and makes
       them about the object file, as GCC does. */
    if (opts.deps && object) {
        if (!opts.deps_has_file) {
            char *dot = NULL;
            snprintf(dep_file, sizeof (dep_file), "%s", object);
            dot = strrchr(dep_file, '.');
            if (dot && !strchr(dot, '/')) {
                *dot = '\0';
            }
            strncat(dep_file, ".d", sizeof (dep_file) - strlen(dep_file) - 1);
            vector_push_back(cmd, strdup("-MF"));
            vector_push_back(cmd, strdup(dep_file));
        }
        if (!opts.deps_has_target) {
            vector_push_back(cmd, strdup("-MT"));
            vector_push_back(cmd, strdup(object));
        }
    }

    if (kind == INPUT_ASM_CPP) {
        vector_push_back(cmd, strdup("-x"));
        vector_push_back(cmd, strdup("assembler-with-cpp"));
    }
    vector_push_back(cmd, strdup(input));

    if (output) {
        vector_push_back(cmd, strdup("-o"));
        vector_push_back(cmd, strdup(output));
    }

    int rc = run(&cmd);

    vector_foreach(cmd, i) {
        free(vector_at(cmd, i));
    }
    vector_free(cmd);

    if (rc != 0) {
        exit(1);
    }
}



/**********************************************
 **             Compilation                  **
 **********************************************/
static void configure_diag()
{
    struct diag_config diag_config = {
        .ignore_warns  = 0,
        .show_location = 1
    };
    weak_diag_set_config(&diag_config);
}

static void copy_file(const char *from, const char *to)
{
    FILE  *in  = fopen(from, "rb");
    FILE  *out = in ? fopen(to, "wb") : NULL;
    char   buf[65536];
    size_t n   = 0;

    if (!in || !out) {
        fatal("cannot copy %s to %s: %s", from, to, strerror(errno));
    }
    while ((n = fread(buf, 1, sizeof (buf), in)) > 0) {
        if (fwrite(buf, 1, n, out) != n) {
            fatal("cannot write %s: %s", to, strerror(errno));
        }
    }

    fclose(in);
    if (fclose(out) != 0) {
        fatal("cannot write %s: %s", to, strerror(errno));
    }
}

/* Assembler source to object file by the system assembler
   (`as`, or $FCC_AS). */
static void assemble(const char *source, const char *object, const str_vector_t *args)
{
    const char  *as  = getenv("FCC_AS");
    str_vector_t cmd = {0};

    vector_push_back(cmd, strdup(as && *as ? as : "as"));
    vector_push_back(cmd, strdup("--64"));
    if (args) {
        vector_foreach(*args, i) {
            vector_push_back(cmd, strdup(vector_at(*args, i)));
        }
    }
    vector_push_back(cmd, strdup(source));
    vector_push_back(cmd, strdup("-o"));
    vector_push_back(cmd, strdup(object));

    int rc = run(&cmd);
    vector_foreach(cmd, i) {
        free(vector_at(cmd, i));
    }
    vector_free(cmd);
    if (rc != 0) {
        exit(1);
    }
}

/* Functions of asm statements with operands (see front_end/parse/
   asm.h) are assembled by the system assembler (`as`, or $FCC_AS)
   and linked into the object by `ld -r`. */
static void merge_asm(const char *object)
{
    const char  *text   = asm_thunks_text();
    str_vector_t cmd    = {0};
    str_vector_t labels = {0};

    if (!*text) {
        return;
    }

    char *s_path  = make_temp(".s");
    char *o_path  = make_temp(".o");
    char *merged  = make_temp(".o");
    FILE *f       = fopen(s_path, "w");

    if (!f || fputs(text, f) == EOF) {
        fatal("cannot write %s: %s", s_path, strerror(errno));
    }

    /* Labels of file scope asm are known to C code of the same unit
       only. They are global until objects are merged. */
    char *names = strdup(asm_file_labels());
    for (char *name = strtok(names, ","); name; name = strtok(NULL, ",")) {
        fprintf(f, "\t.globl %s\n", name);
        vector_push_back(labels, strdup(name));
    }
    free(names);

    if (fclose(f) != 0) {
        fatal("cannot write %s: %s", s_path, strerror(errno));
    }

    assemble(s_path, o_path, NULL);

    vector_push_back(cmd, strdup("ld"));
    vector_push_back(cmd, strdup("-r"));
    vector_push_back(cmd, strdup(object));
    vector_push_back(cmd, strdup(o_path));
    vector_push_back(cmd, strdup("-o"));
    vector_push_back(cmd, strdup(merged));

    int rc = run(&cmd);

    vector_foreach(cmd, i) {
        free(vector_at(cmd, i));
    }
    vector_free(cmd);
    if (rc != 0) {
        exit(1);
    }

    if (labels.count > 0) {
        str_vector_t local = {0};
        vector_push_back(local, strdup("objcopy"));
        vector_foreach(labels, i) {
            vector_push_back(local, strdup("-L"));
            vector_push_back(local, vector_at(labels, i));
        }
        vector_push_back(local, strdup(merged));
        rc = run(&local);
        vector_foreach(local, i) {
            free(vector_at(local, i));
        }
        vector_free(local);
        vector_free(labels);
        if (rc != 0) {
            exit(1);
        }
    }

    copy_file(merged, object);
}

/* Definitions of __atomic builtins and intrinsics, which generated
   code calls. */
static void add_helpers()
{
    uint64_t                     count  = 0;
    const struct back_end_reloc *relocs = back_end_relocs(&count);

    for (uint64_t i = 0; i < count; ++i) {
        const char *name = relocs[i].sym;
        if (strstr(name, "atomic_") || !strncmp(name, "_mm_", 4)) {
            asm_helper_add(name);
        }
    }
}

/* Preprocessed translation unit to relocatable object file.
   Compilation error terminates program, as diagnostic is
   already printed. */
static void compile_object(const char *preprocessed, const char *object)
{
    static struct ast_node *ast;
    static struct ir_unit   ir;

    /* Unit is linked with others. */
    ana_set_whole_program(0);

    if (setjmp(weak_fatal_error_buf)) {
        exit(1);
    }

    ast = front_end_pipeline(preprocessed);
    ir  = ir_gen(ast);
    ast_node_cleanup(ast);

    ir_type_pass(&ir);
    ir_cfg_build(&ir);
    if (opts.optimize) {
        ir_opt(&ir);
    }

    struct codegen_output out = {0};
    back_end_init(&out);
    back_end_set_relocatable(1);
    back_end_set_separate_sections(opts.function_sections, opts.data_sections);
    back_end_gen(&ir);
    add_helpers();
    if (opts.mode == MODE_ASSEMBLE) {
        back_end_emit_asm(&out, object, asm_thunks_text());
        ir_unit_cleanup(&ir);
        return;
    }
    back_end_emit_object(&out, object);
    ir_unit_cleanup(&ir);
    merge_asm(object);
}

/* Compile single source input according to the mode.
   For linking, path of temporary object file is returned. */
static char *compile(struct input *in)
{
    char *object = NULL;
    char *i_path = NULL;

    if (in->kind == INPUT_HEADER && opts.mode != MODE_PREPROCESS) {
        fatal("%s: precompiled headers are not supported", in->name);
    }

    if (opts.mode == MODE_COMPILE) {
        object = output_name(in->name, ".o");
    } else if (opts.mode == MODE_ASSEMBLE) {
        object = output_name(in->name, ".s");
    } else if (opts.mode == MODE_LINK) {
        object = strdup(make_temp(".o"));
    }

    if (in->kind == INPUT_C || in->kind == INPUT_HEADER || in->kind == INPUT_ASM_CPP) {
        if (opts.mode == MODE_PREPROCESS) {
            preprocess(in->kind, in->path, opts.output, NULL);
            return NULL;
        }
        i_path = make_temp(in->kind == INPUT_ASM_CPP ? ".s" : ".i");
        /* Dependencies are about the object, which user asked for. */
        preprocess(in->kind, in->path, i_path, opts.mode != MODE_LINK ? object : NULL);
    } else {
        if (opts.mode == MODE_PREPROCESS) {
            warning("%s: preprocessed input is not preprocessed again", in->path);
            return NULL;
        }
        i_path = in->path;
    }

    if (in->kind == INPUT_ASM || in->kind == INPUT_ASM_CPP) {
        if (opts.mode == MODE_ASSEMBLE) {
            copy_file(i_path, object);
        } else {
            assemble(i_path, object, &opts.as_args);
        }
    } else {
        compile_object(i_path, object);
    }

    if (opts.mode != MODE_LINK) {
        free(object);
        return NULL;
    }
    return object;
}



/**********************************************
 **                Linking                   **
 **********************************************/
/* Objects, libraries and options are given to system linker
   driver in order of command line, sources are replaced with
   their objects. */
static void link_program(str_vector_t *objects)
{
    str_vector_t cmd    = {0};
    const char  *ld     = getenv("FCC_LD");
    size_t       next_o = 0;

    vector_push_back(cmd, strdup(ld && *ld ? ld : "cc"));

    /* Build systems (CMake) take directories of libraries from
       verbose output of linker. */
    if (opts.verbose) {
        vector_push_back(cmd, strdup("-v"));
    }

    vector_foreach(opts.inputs, i) {
        struct input *in = &vector_at(opts.inputs, i);

        if (in->kind == INPUT_LINK) {
            vector_push_back(cmd, strdup(in->path));
        } else {
            vector_push_back(cmd, strdup(vector_at(*objects, next_o++)));
        }
    }

    /* __atomic and __sync builtins of prelude are functions
       of libatomic (as GCC calls them, when it cannot inline). */
    vector_push_back(cmd, strdup("-Wl,--push-state,--as-needed"));
    vector_push_back(cmd, strdup("-latomic"));
    vector_push_back(cmd, strdup("-Wl,--pop-state"));

    vector_push_back(cmd, strdup("-o"));
    vector_push_back(cmd, strdup(opts.output ? opts.output : "a.out"));

    int rc = run(&cmd);

    vector_foreach(cmd, i) {
        free(vector_at(cmd, i));
    }
    vector_free(cmd);

    if (rc != 0) {
        exit(1);
    }
}

static int driver(int argc, char *argv[])
{
    str_vector_t objects = {0};
    size_t       sources = 0;

    parse_options(argc, argv);
    if (opts.stdin_without_lang && opts.mode != MODE_PREPROCESS) {
        fatal("-E or -x required when input is from standard input");
    }
    configure_diag();
    atexit(remove_temp_files);

    vector_foreach(opts.inputs, i) {
        sources += vector_at(opts.inputs, i).kind != INPUT_LINK;
    }

    if (sources == 0 && (opts.mode != MODE_LINK || opts.inputs.count == 0)) {
        fatal("no input files");
    }

    if (opts.output && opts.mode != MODE_LINK && sources > 1) {
        fatal("cannot specify '-o' with '-c', '-S' or '-E' with multiple files");
    }

    vector_foreach(opts.inputs, i) {
        struct input *in = &vector_at(opts.inputs, i);

        if (in->kind == INPUT_LINK) {
            if (opts.mode != MODE_LINK && in->path[0] != '-') {
                warning("%s: linker input file unused because linking not done", in->name);
            }
            continue;
        }

        char *object = compile(in);
        if (object) {
            vector_push_back(objects, object);
        }
    }

    if (opts.mode == MODE_LINK) {
        link_program(&objects);
    }

    return 0;
}



/**********************************************
 **         Compiler developer tools         **
 **********************************************/
static void tokens_cleanup(tok_array_t *toks)
{
    for (uint64_t i = 0; i < toks->count; ++i) {
        struct token *t = &toks->data[i];
        if (t->data) {
            free(t->data);
        }
    }
    vector_free(*toks);
}

static tok_array_t *gen_tokens(const char *filename)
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
    weak_set_source_filename(filename);
    weak_set_source_stream(yyin);
    yylex();
    fseek(yyin, 0, SEEK_SET);

    return lex_consumed_tokens();
}

static struct ir_unit gen_ir(const char *filename)
{
    tok_array_t *tokens = gen_tokens(filename);
    parse_set_short_wchar(opts.short_wchar);
    struct ast_node *ast = parse(tokens->data, tokens->data + tokens->count);
    tokens_cleanup(tokens);
    return ir_gen(ast);
}

static void dump_tokens(tok_array_t *toks)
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

/* IR optimizer runs with -O1 and higher only, as for compilation. */
static void opt(struct ir_unit *ir)
{
    ir_cfg_build(ir);
    ir_type_pass(ir);
    if (opts.optimize) {
        smt_verify_pass(ir, ir_opt, "opt");
    }
}

#ifdef CONFIG_USE_BACKEND_EVAL
static void run_backend(const char *filename, unused const char *output)
{
    struct ir_unit unit = gen_ir(filename);
    opt(&unit);

    int r = eval(&unit);
    printf("Exit with %d\n", r);
}
#endif /* CONFIG_USE_BACKEND_EVAL */

#if defined CONFIG_USE_BACKEND_RISC_V || defined CONFIG_USE_BACKEND_X86_64
static void run_backend(const char *filename, const char *elf)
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

static void configure_ast(bool simple)
{
    struct ast_dump_config ast_config = {
        .omit_pos = simple,
        .colored  = 1
    };
    ast_dump_set_config(&ast_config);
}

/* Compiler stages of single file. It is preprocessed as for
   compilation (with prelude, -I, -D and -U options), unless
   --no-preprocess is given. Program, which is produced, writes
   result of `main` to stdout, as test programs do. */
static void print_verify_summary()
{
    struct smt_stats s = smt_verify_stats();

    fprintf(stderr,
        "[z3] total: %lu proved, %lu bounded, %lu refuted, %lu unknown, "
        "%lu unsupported, %lu no solver, %lu unchanged\n",
        s.proved, s.bounded, s.refuted, s.unknown,
        s.unsupported, s.no_solver, s.unchanged);
}

static void dev_tools(int argc, char *argv[])
{
    bool  no_cpp      = 0;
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

    for (int i = 1; i < argc; ++i) {
        if      (!strcmp(argv[i], "--dump-tokens"))     { tokens      = 1; }
        else if (!strcmp(argv[i], "--dump-ast"))        { ast         = 1; }
        else if (!strcmp(argv[i], "--dump-ast-simple")) { ast_simple  = 1; }
        else if (!strcmp(argv[i], "--dump-ir"))         { ir          = 1; }
        else if (!strcmp(argv[i], "--read-ir"))         { read_bin_ir = 1; }
        else if (!strcmp(argv[i], "--godbolt"))         { godbolt     = 1; }
        else if (!strcmp(argv[i], "--output"))          { output_i    = i + 1; }
        else if (!strcmp(argv[i], "--input"))           { input_i     = i + 1; }
        else if (!strcmp(argv[i], "--no-preprocess"))   { no_cpp      = 1; }
        else if (starts_with(argv[i], "-O"))            { opts.optimize = strcmp(argv[i], "-O0") != 0; }
        else if (starts_with(argv[i], "-I") || starts_with(argv[i], "-D") || starts_with(argv[i], "-U")) {
            const char opt[3] = { argv[i][0], argv[i][1], '\0' };
            push_cpp(opt, option_value(argc, argv, &i, opt));
        }
    }

    if (input_i == -1 || input_i >= argc) {
        puts("No input file was given.");
        return;
    }

    input = argv[input_i];
    output = output_i > 0 && output_i < argc ? argv[output_i] : "a.out";

    /* Source as it is compiled: with prelude and headers. Line
       markers keep locations of the original file. */
    const char *source = input;
    if (!no_cpp && !read_bin_ir) {
        atexit(remove_temp_files);
        input = make_temp(".i");
        preprocess(INPUT_C, source, input, NULL);
    }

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
        tok_array_t *tokens = gen_tokens(input);
        parse_set_short_wchar(opts.short_wchar);
        struct ast_node *ast = parse(tokens->data, tokens->data + tokens->count);
        ast_dump(stdout, ast);
        ast_node_cleanup(ast);
        tokens_cleanup(tokens);
        exit(0);
    }

    if (ir) {
        struct ir_unit unit = gen_ir(input);
        printf("%sRaw IR:%s\n", color_light_yellow, color_end);
        ir_dump_unit(stdout, &unit);
        /* With FCC_VERIFY each optimization pass is checked, see
           middle_end/smt/smt.h. Without optimizations there is
           nothing to check, so they are enabled. */
        bool verify = smt_verify_enabled();
        if (opts.optimize || verify) {
            opts.optimize = 1;
            /* Reports go to stderr, keep them after the dump. */
            fflush(stdout);
            opt(&unit);
            printf("\n%sOptimized IR:%s\n", color_light_yellow, color_end);
            ir_dump_unit(stdout, &unit);
        }
        if (verify) {
            fflush(stdout);
            print_verify_summary();
        }
        ir_unit_cleanup(&unit);
        exit(0);
    }

#if defined CONFIG_USE_BACKEND_RISC_V || defined CONFIG_USE_BACKEND_X86_64
    if (godbolt) {
        struct ir_unit unit = gen_ir(input);
        opt(&unit);
        back_end_view(&unit, source);
        ir_unit_cleanup(&unit);
        exit(0);
    }
#else
    (void) godbolt;
#endif /* CONFIG_USE_BACKEND_X86_64 || CONFIG_USE_BACKEND_RISC_V */

    if (read_bin_ir) {
        struct ir_unit unit = ir_read_binary(input);
        ir_dump_unit(stdout, &unit);
        ir_unit_cleanup(&unit);
        exit(0);
    }

    run_backend(input, output);
}



/**********************************************
 **             Driver code                  **
 **********************************************/
static void help()
{
    printf(
        "Usage: %s [options] file...\n"
        "\n"
        "Options compatible with GCC:\n"
        "  -c                       Compile to object file\n"
        "  -S                       Compile to assembler source\n"
        "  -E                       Preprocess only\n"
        "  -o <file>                Place the output into <file>\n"
        "  -I <dir>, -D <macro>[=<val>], -U <macro>, -include <file>,\n"
        "  -isystem <dir>, -iquote <dir>, -std=<std>, -nostdinc\n"
        "                           Passed to preprocessor\n"
        "  -M, -MM, -MD, -MMD, -MF <file>, -MT <target>, -MQ <target>, -MP\n"
        "                           Generate dependencies\n"
        "  -L <dir>, -l <library>, -Wl,<options>, -shared, -static, ...\n"
        "                           Passed to linker\n"
        "  -x <language>            Language of following inputs (c, cpp-output,\n"
        "                           c-header, assembler, assembler-with-cpp)\n"
        "  -v, --version, -dumpversion, -dumpmachine\n"
        "\n"
        "  -O0 (default) disables IR optimizations, other -O* enable them.\n"
        "  -W*, -w, -g*, -f*, -m*, -pedantic, -pipe, -static are ignored.\n"
        "\n"
        "Preprocessor is `cpp`, assembler is `as` and linker is `cc`, they can be\n"
        "changed with FCC_CPP, FCC_AS and FCC_LD environment variables. Builtins of GCC are defined\n"
        "in <bin>/../lib/fcc/prelude.h, included before each file, FCC_PRELUDE\n"
        "changes it.\n"
        "\n"
        "Compiler developer options (single file, preprocessed with prelude\n"
        "as for compilation, -I, -D, -U are accepted, IR is optimized with -O1+):\n"
        "  --input <file> [--output <file>] [--no-preprocess]\n"
        "  --dump-tokens, --dump-ast, --dump-ast-simple, --dump-ir,\n"
        "  --read-ir, --godbolt\n"
        "\n"
        "FCC_VERIFY=1 with --dump-ir checks every optimization with z3,\n"
        "FCC_VERIFY=strict also aborts on a counterexample.\n",
        prog
    );
}

int main(int argc, char *argv[])
{
    prog = strrchr(argv[0], '/') ? strrchr(argv[0], '/') + 1 : argv[0];
    tty  = isatty(STDERR_FILENO);

    if (argc < 2) {
        fatal("no input files");
    }

    for (int i = 1; i < argc; ++i) {
        if (is_dev_option(argv[i])) {
            configure_diag();
            if (!setjmp(weak_fatal_error_buf)) {
                dev_tools(argc, argv);
                return 0;
            }
            return 1;
        }
    }

    return driver(argc, argv);
}

/*
Left my home with just my jeans
No money and no stash
Aimed to Philadelphia
I need a place to crash
Cold in Philadelphia
Cold in Philadelphia

Back in Philly Abdullah struggling
To make the rent
Winter coming soon but the heating bill spent
His sons picked on in school
Suffer from embarrassment
They been here for a year
And only speak Arabic
They stayed where they was
They would be killed by Assad
But the trouble and the struggle
Is fulfilling to God

Excuse me please sir, if you will
Can you spare a dime?
Do you have a cigarette
To help me pass the time?
Cold in Philadelphia
Cold in Philadelphia
*/
