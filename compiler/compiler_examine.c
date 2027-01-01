/* compiler_examine.c - Interactive viewer of compilation stages.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "back_end/back_end.h"
#include "back_end/emit.h"
#include "back_end/tools.h"
#include "front_end/anal/anal.h"
#include "front_end/ast/ast.h"
#include "front_end/ast/ast_dump.h"
#include "front_end/lex/lex.h"
#include "front_end/parse/parse.h"
#include "front_end/pipeline.h"
#include "middle_end/ir/gen.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_dump.h"
#include "middle_end/ir/type.h"
#include "middle_end/opt/opt.h"
#include "util/diagnostic.h"
#include "util/lexical.h"
#include "util/vector.h"
#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/wait.h>
#include <termios.h>
#include <unistd.h>

void *diag_error_memstream = NULL;
void *diag_warn_memstream = NULL;

extern FILE *yyin;
extern int yylex();

typedef vector_t(char *) str_vector_t;

static const char *prog = "fcc-examine";

static struct {
    const char   *source;
    str_vector_t  args;     /* Everything for `fcc -E`. */
    bool          optimize;
    bool          all;
    bool          short_wchar;
} opts = { .optimize = 1 };


/**********************************************
 **                Stages                    **
 **********************************************/

/* Compiler runs in a child process and reports stages through a file.
   Whatever happens to it (compile error, failed assertion, crash
   inside of an optimization), stages before that can be examined. */
enum stage_kind {
    STAGE_TEXT,
    STAGE_IR,
    /* Pass, which changed nothing. Has no text. */
    STAGE_UNCHANGED
};

struct stage_header {
    enum stage_kind kind;
    char            title[64];
    size_t          size;
};

struct stage {
    enum stage_kind kind;
    char            title[64];
    char            note[512];  /* Passes, which changed nothing. */
    char           *text;
    str_vector_t    lines;      /* Point to `text`. */
    int             top;        /* First line on the screen. */
};

static vector_t(struct stage) stages;

static FILE *stage_file;
/* Stage being written. */
static FILE *stage_mem;
static char *stage_buf;
static size_t stage_size;

static FILE *stage_begin()
{
    stage_mem = open_memstream(&stage_buf, &stage_size);
    if (!stage_mem) {
        weak_driver_fatal(prog, "open_memstream(): %s", strerror(errno));
    }
    return stage_mem;
}

static void stage_write(enum stage_kind kind, const char *title, const char *text, size_t size)
{
    struct stage_header h = { .kind = kind, .size = size };

    snprintf(h.title, sizeof (h.title), "%s", title);
    fwrite(&h, sizeof (h), 1, stage_file);
    fwrite(text, 1, size, stage_file);
    /* The next pass may crash. */
    if (fflush(stage_file) != 0) {
        weak_driver_fatal(prog, "cannot write stage: %s", strerror(errno));
    }
}

static void stage_end(enum stage_kind kind, const char *title)
{
    fclose(stage_mem);
    stage_write(kind, title, stage_buf, stage_size);
    free(stage_buf);
}

static void stage_push(enum stage_kind kind, const char *title, char *text)
{
    struct stage s = { .kind = kind, .text = text };

    snprintf(s.title, sizeof (s.title), "%s", title);
    while (*text) {
        char *end = strchr(text, '\n');

        vector_push_back(s.lines, text);
        if (!end) {
            break;
        }
        *end = '\0';
        text = end + 1;
    }
    vector_push_back(stages, s);
}

static char *read_rest(FILE *f, size_t size)
{
    char *text = weak_calloc(size + 1, 1);

    if (fread(text, 1, size, f) != size) {
        weak_driver_fatal(prog, "cannot read temporary file");
    }
    /* Text is shown as C string. */
    for (size_t i = 0; i < size; ++i) {
        if (!text[i]) {
            text[i] = '?';
        }
    }
    return text;
}

static void stages_read()
{
    struct stage_header h;

    rewind(stage_file);
    while (fread(&h, sizeof (h), 1, stage_file) == 1) {
        if (h.kind == STAGE_UNCHANGED) {
            struct stage *s   = &vector_back(stages);
            size_t        len = strlen(s->note);

            snprintf(s->note + len, sizeof (s->note) - len, "%s%s", len ? ", " : "", h.title);
            continue;
        }
        stage_push(h.kind, h.title, read_rest(stage_file, h.size));
    }
}



/**********************************************
 **               Compilation                **
 **********************************************/

/* Functions defined by the examined file. */
static str_vector_t own_fns;

static bool is_own_file(const char *file)
{
    return opts.all || !file || !strcmp(file, opts.source);
}

static bool is_own_fn(const char *name)
{
    if (opts.all) {
        return 1;
    }
    vector_foreach(own_fns, i) {
        if (!strcmp(vector_at(own_fns, i), name)) {
            return 1;
        }
    }
    return 0;
}

static void examine_source()
{
    FILE   *mem  = stage_begin();
    FILE   *f    = fopen(opts.source, "r");
    char   *line = NULL;
    size_t  cap  = 0;
    int     no   = 0;

    if (!f) {
        weak_driver_fatal(prog, "%s: %s", opts.source, strerror(errno));
    }
    while (getline(&line, &cap, f) >= 0) {
        line[strcspn(line, "\r\n")] = '\0';
        fprintf(mem, "%s%5d%s  %s\n", color_yellow, ++no, color_end, line);
    }
    free(line);
    fclose(f);
    stage_end(STAGE_TEXT, "Source code");
}

static void examine_tokens(const char *input)
{
    FILE *mem = stage_begin();

    lex_reset_state();
    lex_init_state();
    yyin = fopen(input, "r");
    if (!yyin) {
        weak_driver_fatal(prog, "%s: %s", input, strerror(errno));
    }
    weak_set_source_filename(input);
    weak_set_source_stream(yyin);
    yylex();

    tok_array_t *toks = lex_consumed_tokens();
    vector_foreach(*toks, i) {
        struct token *t = &vector_at(*toks, i);

        if (!is_own_file(lex_file_name(t->file_idx))) {
            continue;
        }
        fprintf(mem, "%s%5u:%-4u%s %s%-16s%s %s\n",
            color_yellow, t->line_no, t->col_no, color_end,
            color_green, tok_to_string(t->type), color_end,
            t->data ? t->data : "");
    }
    lex_reset_state();
    stage_end(STAGE_TEXT, "Tokens");
}

/* AST is the one IR is generated from: lowered and with implicit
   casts. */
static struct ast_node *examine_ast(const char *input)
{
    struct ast_dump_config config = { .omit_pos = 0, .colored = 1 };
    struct ast_node       *ast    = front_end_pipeline(input);
    struct ast_compound   *unit   = ast->ast;
    FILE                  *mem    = stage_begin();

    ast_dump_set_config(&config);
    for (uint64_t i = 0; i < unit->size; ++i) {
        struct ast_node *decl = unit->stmts[i];

        if (!is_own_file(decl->file)) {
            continue;
        }
        if (decl->type == AST_FUNCTION_DECL) {
            struct ast_fn_decl *fn = decl->ast;
            vector_push_back(own_fns, strdup(fn->name));
        }
        ast_dump(mem, decl);
    }
    stage_end(STAGE_TEXT, "AST");
    return ast;
}

/* Globals are not touched by optimizations, but are missing in the
   unit given to the observer. */
static struct ir_unit globals;
static char          *last_ir;
static int            opt_no;

static char *dump_ir(struct ir_unit *ir, size_t *size)
{
    char *buf = NULL;
    FILE *mem = open_memstream(&buf, size);

    ir_dump_unit(mem, &globals);
    for (struct ir_node *it = ir->fn_decls; it; it = it->next) {
        struct ir_fn_decl *fn = it->ir;

        if (is_own_fn(fn->name)) {
            fputc('\n', mem);
            ir_dump(mem, fn);
        }
    }
    fclose(mem);
    return buf;
}

static void examine_ir(const char *title, struct ir_unit *ir)
{
    size_t size = 0;

    free(last_ir);
    last_ir = dump_ir(ir, &size);
    stage_write(STAGE_IR, title, last_ir, size);
}

static void examine_pass(const char *pass, int round, struct ir_unit *ir)
{
    char   title[64];
    char   name[40];
    size_t size = 0;
    char  *text = dump_ir(ir, &size);

    if (round) {
        snprintf(name, sizeof (name), "%s #%d", pass, round);
    } else {
        snprintf(name, sizeof (name), "%s", pass);
    }

    if (!strcmp(text, last_ir)) {
        stage_write(STAGE_UNCHANGED, name, "", 0);
        free(text);
        return;
    }
    free(last_ir);
    last_ir = text;
    snprintf(title, sizeof (title), "Optimization %d: %s", ++opt_no, name);
    stage_write(STAGE_IR, title, text, size);
}

static void examine_raw_ir(struct ir_unit *ir)
{
    /* Prelude and headers declare a lot of external objects. */
    globals.globals = weak_calloc(ir->globals_count + 1, sizeof (struct ir_global));
    for (uint64_t i = 0; i < ir->globals_count; ++i) {
        if (opts.all || !ir->globals[i].is_extern) {
            globals.globals[globals.globals_count++] = ir->globals[i];
        }
    }
    examine_ir("Raw IR", ir);
}

#if defined CONFIG_USE_BACKEND_RISC_V || defined CONFIG_USE_BACKEND_X86_64
static void examine_asm(struct ir_unit *ir, const char *object)
{
    struct codegen_output  out  = {0};
    char                   cmd[4096 + 64];
    char                  *line = NULL;
    size_t                 cap  = 0;
    bool                   own  = 0;

    back_end_init(&out);
#ifdef CONFIG_USE_BACKEND_X86_64
    back_end_set_relocatable(1);
    back_end_gen(ir);
    back_end_emit_object(&out, object);
    const char *flags = "-dr";
#else
    /* Object files are supported only for x86-64, so the file must be
       the whole program. Its .text is not marked as executable, so -d
       skips it. */
    const char *flags = "-D -j .text";
    back_end_gen(ir);
    back_end_emit(&out, object);
#endif

    snprintf(cmd, sizeof (cmd), "%s %s '%s'", __back_end_tool_objdump, flags, object);
    FILE *p = popen(cmd, "r");
    if (!p) {
        weak_driver_fatal(prog, "cannot run objdump: %s", strerror(errno));
    }

    FILE *mem = stage_begin();
    while (getline(&line, &cap, p) >= 0) {
        char *name = strchr(line, '<');
        char *end  = strstr(line, ">:\n");

        /* `0000000000000000 <main>:` */
        if (line[0] != ' ' && line[0] != '\t' && name && end) {
            *end = '\0';
            own = is_own_fn(name + 1);
            if (own) {
                fprintf(mem, "%s%s%s:\n", color_cyan, name + 1, color_end);
            }
            continue;
        }
        if (own) {
            fputs(line, mem);
        }
    }
    free(line);
    if (pclose(p) != 0) {
        weak_driver_fatal(prog, "objdump failed");
    }
    stage_end(STAGE_TEXT, "Assembly");
}
#endif /* CONFIG_USE_BACKEND_RISC_V || CONFIG_USE_BACKEND_X86_64 */

/* The same steps as of compile_object() in compiler.c. */
static void examine(const char *input, const char *object)
{
    static struct ast_node *ast;
    static struct ir_unit   ir;
    struct diag_config      diag = { .ignore_warns = 0, .show_location = 1 };

    weak_diag_set_config(&diag);
    ana_set_whole_program(0);
    parse_set_short_wchar(opts.short_wchar);

    if (setjmp(weak_fatal_error_buf)) {
        exit(1);
    }

    examine_tokens(input);
    ast = examine_ast(input);
    ir  = ir_gen(ast);
    examine_raw_ir(&ir);

    ir_type_pass(&ir);
    ir_cfg_build(&ir);
    if (opts.optimize) {
        ir_opt_set_observer(examine_pass);
        ir_opt(&ir);
    }
#if defined CONFIG_USE_BACKEND_RISC_V || defined CONFIG_USE_BACKEND_X86_64
    examine_asm(&ir, object);
#else
    (void) object;
#endif
}



/**********************************************
 **             Child processes              **
 **********************************************/
static char *make_temp(const char *suffix)
{
    const char *dir = getenv("TMPDIR");
    char        path[4096];

    snprintf(path, sizeof (path), "%s/fcc-examine-XXXXXX%s", dir && *dir ? dir : "/tmp", suffix);
    int fd = mkstemps(path, strlen(suffix));
    if (fd < 0) {
        weak_driver_fatal(prog, "cannot create temporary file: %s", strerror(errno));
    }
    close(fd);
    return strdup(path);
}

static void preprocess(const char *output)
{
    str_vector_t  cmd     = {0};
    const char   *prelude = getenv("FCC_PRELUDE");
    char          dir[4096];
    char          fcc[4096 + 64];
    char          path[4096 + 64];
    ssize_t       n = readlink("/proc/self/exe", dir, sizeof (dir) - 1);

    if (n <= 0) {
        weak_driver_fatal(prog, "cannot find own executable: %s", strerror(errno));
    }
    dir[n] = '\0';
    *strrchr(dir, '/') = '\0';
    snprintf(fcc,  sizeof (fcc),  "%s/fcc", dir);
    snprintf(path, sizeof (path), "%s/../../compiler/prelude.h", dir);

    vector_push_back(cmd, fcc);
    vector_push_back(cmd, "-include");
    vector_push_back(cmd, prelude && *prelude ? (char *) prelude : path);
    vector_foreach(opts.args, i) {
        vector_push_back(cmd, vector_at(opts.args, i));
    }
    /* The last one wins, if there are -c and -o already. */
    vector_push_back(cmd, "-E");
    vector_push_back(cmd, "-o");
    vector_push_back(cmd, (char *) output);
    vector_push_back(cmd, NULL);

    execv(fcc, cmd.data);
    weak_driver_fatal(prog, "cannot execute `%s`: %s", fcc, strerror(errno));
}

/* Returns wait status. Output of the child goes to `log`. */
static int run_child(FILE *log, void (*fn)(const char *, const char *), const char *a, const char *b)
{
    int   status = 0;
    pid_t pid    = 0;

    fflush(NULL);
    pid = fork();
    if (pid < 0) {
        weak_driver_fatal(prog, "fork(): %s", strerror(errno));
    }
    if (pid == 0) {
        dup2(fileno(log), STDOUT_FILENO);
        dup2(fileno(log), STDERR_FILENO);
        fn(a, b);
        exit(0);
    }
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            weak_driver_fatal(prog, "waitpid(): %s", strerror(errno));
        }
    }
    return status;
}

static void preprocess_child(const char *output, unused const char *b)
{
    preprocess(output);
}

/* Returns 1 if all stages are done. */
static bool compile()
{
    char *input  = make_temp(".i");
    char *object = make_temp(".o");
    FILE *log    = tmpfile();
    int   status = 0;

    stage_file = tmpfile();
    if (!log || !stage_file) {
        weak_driver_fatal(prog, "cannot create temporary file: %s", strerror(errno));
    }

    examine_source();
    status = run_child(log, preprocess_child, input, NULL);
    if (status == 0) {
        status = run_child(log, examine, input, object);
    }
    unlink(input);
    unlink(object);
    free(input);
    free(object);

    stages_read();

    fseek(log, 0, SEEK_END);
    size_t size = (size_t) ftell(log);
    rewind(log);
    char *text = read_rest(log, size);
    fclose(log);
    fclose(stage_file);

    if (status == 0) {
        /* Warnings. They stay in the terminal after exit. */
        fputs(text, stderr);
        free(text);
        return 1;
    }

    char title[64];
    if (WIFSIGNALED(status)) {
        snprintf(title, sizeof (title), "Compiler crashed: %s", strsignal(WTERMSIG(status)));
    } else {
        snprintf(title, sizeof (title), "Compilation failed");
    }
    stage_push(STAGE_TEXT, title, text);
    return 0;
}



/**********************************************
 **               Terminal                   **
 **********************************************/
enum key {
    KEY_NONE,
    KEY_QUIT,
    KEY_PREV,
    KEY_NEXT,
    KEY_UP,
    KEY_DOWN,
    KEY_PAGE_UP,
    KEY_PAGE_DOWN,
    KEY_TOP,
    KEY_BOTTOM,
    KEY_SHIFT_LEFT,
    KEY_SHIFT_RIGHT,
    /* KEY_STAGE + n is the stage number n. */
    KEY_STAGE
};

#define SHIFT_STEP  8
/* Header, note, footer. */
#define FRAME_LINES 3

static struct termios         term_orig;
static volatile sig_atomic_t  term_quit;
static int                    term_rows;
static int                    term_cols;

static void on_signal(int sig)
{
    /* SIGWINCH only interrupts read(). */
    if (sig != SIGWINCH) {
        term_quit = 1;
    }
}

static void term_restore()
{
    /* Main screen, visible cursor. */
    fputs("\033[?25h\033[?1049l", stdout);
    fflush(stdout);
    tcsetattr(STDIN_FILENO, TCSANOW, &term_orig);
}

static void term_init()
{
    struct termios   raw;
    struct sigaction sa;

    if (tcgetattr(STDIN_FILENO, &term_orig) < 0) {
        weak_driver_fatal(prog, "tcgetattr(): %s", strerror(errno));
    }
    raw = term_orig;
    /* Ctrl-C is read as a key, so terminal is always restored. */
    raw.c_lflag &= ~(ICANON | ECHO | ISIG);
    raw.c_cc[VMIN]  = 1;
    raw.c_cc[VTIME] = 0;
    tcsetattr(STDIN_FILENO, TCSANOW, &raw);
    atexit(term_restore);

    memset(&sa, 0, sizeof (sa));
    sa.sa_handler = on_signal;
    sigaction(SIGWINCH, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGHUP, &sa, NULL);

    fputs("\033[?1049h\033[?25l", stdout);
}

static void term_update_size()
{
    struct winsize ws;

    term_rows = 24;
    term_cols = 80;
    if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) == 0 && ws.ws_row && ws.ws_col) {
        term_rows = ws.ws_row;
        term_cols = ws.ws_col;
    }
}

/* The rest of escape sequence comes at once, unlike the next key
   after a single Escape. */
static int read_seq_byte()
{
    struct pollfd p = { .fd = STDIN_FILENO, .events = POLLIN };
    char          c = 0;

    if (poll(&p, 1, 50) <= 0 || read(STDIN_FILENO, &c, 1) != 1) {
        return -1;
    }
    return c;
}

static enum key read_escape()
{
    int intro = read_seq_byte();
    int num   = 0;
    int c     = 0;

    if (intro != '[' && intro != 'O') {
        return KEY_NONE;
    }
    /* Parameters, then the final byte: `ESC [ 5 ~`, `ESC [ 1 ; 5 C`. */
    while ((c = read_seq_byte()) >= 0 && (c < '@' || c > '~')) {
        if (c >= '0' && c <= '9' && num < 1000) {
            num = num * 10 + (c - '0');
        }
    }
    switch (c) {
    case 'A': return KEY_UP;
    case 'B': return KEY_DOWN;
    case 'C': return KEY_NEXT;
    case 'D': return KEY_PREV;
    case 'H': return KEY_TOP;
    case 'F': return KEY_BOTTOM;
    case '~':
        switch (num) {
        case 1: case 7: return KEY_TOP;
        case 4: case 8: return KEY_BOTTOM;
        case 5:         return KEY_PAGE_UP;
        case 6:         return KEY_PAGE_DOWN;
        default:        return KEY_NONE;
        }
    default:
        return KEY_NONE;
    }
}

static int read_key()
{
    char    c = 0;
    ssize_t n = read(STDIN_FILENO, &c, 1);

    if (n < 0 && errno == EINTR) {
        return term_quit ? KEY_QUIT : KEY_NONE;
    }
    if (n != 1) {
        return KEY_QUIT;
    }
    if (c >= '1' && c <= '9') {
        return KEY_STAGE + (c - '1');
    }
    switch (c) {
    case '\x1b':         return read_escape();
    case 'q': case 3:    return KEY_QUIT;
    case 'h':            return KEY_PREV;
    case 'l':            return KEY_NEXT;
    case 'k':            return KEY_UP;
    case 'j':            return KEY_DOWN;
    case 'b':            return KEY_PAGE_UP;
    case ' ':            return KEY_PAGE_DOWN;
    case 'g':            return KEY_TOP;
    case 'G':            return KEY_BOTTOM;
    case '<':            return KEY_SHIFT_LEFT;
    case '>':            return KEY_SHIFT_RIGHT;
    default:             return KEY_NONE;
    }
}

/* Print columns [shift, shift + width) of the line. Color sequences
   take no space and are kept, tabs are expanded. */
static void put_line(const char *s, int shift, int width)
{
    int  col  = 0;
    bool seen = 0;

    while (*s) {
        unsigned char c = (unsigned char) *s;

        if (c == '\033' && s[1] == '[') {
            size_t len = strcspn(s, "m");
            fwrite(s, 1, len + (s[len] == 'm'), stdout);
            s += len + (s[len] == 'm');
            continue;
        }
        if (c == '\t') {
            do {
                if (col >= shift && col < shift + width) {
                    putchar(' ');
                }
            } while (++col % 8);
            ++s;
            continue;
        }
        /* UTF-8 continuation belongs to the previous column. */
        if ((c & 0xC0) == 0x80) {
            if (seen) {
                putchar(c);
            }
            ++s;
            continue;
        }
        seen = col >= shift && col < shift + width;
        if (seen) {
            putchar(c < ' ' || c == 127 ? '?' : c);
        }
        ++col;
        ++s;
    }
    fputs(color_end, stdout);
}

/* Bar in inverted colors through the whole screen. */
static void put_bar(const char *text)
{
    fputs("\033[7m\033[K", stdout);
    put_line(text, 0, term_cols);
}

static int page_size()
{
    return term_rows > FRAME_LINES ? term_rows - FRAME_LINES : 1;
}

static void clamp_top(struct stage *s)
{
    int max = (int) s->lines.count - page_size();

    if (s->top > max) { s->top = max; }
    if (s->top < 0)   { s->top = 0; }
}

static void draw(size_t curr, int shift)
{
    struct stage *s = &vector_at(stages, curr);
    char          buf[1024];
    int           rows  = page_size();
    int           count = (int) s->lines.count;
    int           last  = s->top + rows < count ? s->top + rows : count;

    fputs("\033[H", stdout);
    snprintf(buf, sizeof (buf), " [%lu/%lu] %s",
        (unsigned long) curr + 1, (unsigned long) stages.count, s->title);
    put_bar(buf);

    fputs("\r\n\033[K", stdout);
    if (s->note[0]) {
        snprintf(buf, sizeof (buf), " %sThen no changes by: %s", color_yellow, s->note);
        put_line(buf, 0, term_cols);
    }

    for (int i = 0; i < rows; ++i) {
        fputs("\r\n\033[K", stdout);
        if (s->top + i < count) {
            put_line(vector_at(s->lines, s->top + i), shift, term_cols);
        }
    }

    fputs("\r\n", stdout);
    snprintf(buf, sizeof (buf), " %d-%d/%d | <- %s | -> %s | up/down PgUp/PgDn g/G scroll, </> shift, 1-9 stage, q quit",
        count ? s->top + 1 : 0, last, count,
        curr > 0 ? vector_at(stages, curr - 1).title : "-",
        curr + 1 < stages.count ? vector_at(stages, curr + 1).title : "-");
    put_bar(buf);
    fflush(stdout);
}

static size_t go_to(size_t from, size_t to)
{
    /* Same place of the program, to compare IR before and after. */
    if (vector_at(stages, from).kind == STAGE_IR && vector_at(stages, to).kind == STAGE_IR) {
        vector_at(stages, to).top = vector_at(stages, from).top;
    }
    return to;
}

static void interact(size_t curr)
{
    int shift = 0;

    term_init();
    while (!term_quit) {
        struct stage *s = &vector_at(stages, curr);

        term_update_size();
        clamp_top(s);
        draw(curr, shift);

        int key = read_key();
        switch (key) {
        case KEY_NONE:        break;
        case KEY_QUIT:        return;
        case KEY_PREV:        if (curr > 0)                { curr = go_to(curr, curr - 1); } break;
        case KEY_NEXT:        if (curr + 1 < stages.count) { curr = go_to(curr, curr + 1); } break;
        case KEY_UP:          s->top -= 1;                    break;
        case KEY_DOWN:        s->top += 1;                    break;
        case KEY_PAGE_UP:     s->top -= page_size();          break;
        case KEY_PAGE_DOWN:   s->top += page_size();          break;
        case KEY_TOP:         s->top = 0;                     break;
        case KEY_BOTTOM:      s->top = (int) s->lines.count;  break;
        case KEY_SHIFT_LEFT:  shift = shift > SHIFT_STEP ? shift - SHIFT_STEP : 0; break;
        case KEY_SHIFT_RIGHT: shift += SHIFT_STEP;            break;
        default:
            if ((size_t) (key - KEY_STAGE) < stages.count) {
                curr = go_to(curr, (size_t) (key - KEY_STAGE));
            }
            break;
        }
    }
}

/* Not a terminal: colors are dropped. */
static void print_all()
{
    vector_foreach(stages, i) {
        struct stage *s = &vector_at(stages, i);

        printf("%s===== [%lu/%lu] %s =====\n", i ? "\n" : "",
            (unsigned long) i + 1, (unsigned long) stages.count, s->title);
        if (s->note[0]) {
            printf("Then no changes by: %s\n", s->note);
        }
        vector_foreach(s->lines, j) {
            for (const char *c = vector_at(s->lines, j); *c; ++c) {
                if (c[0] == '\033' && c[1] == '[') {
                    c += strcspn(c, "m");
                    if (!*c) {
                        break;
                    }
                    continue;
                }
                putchar(*c);
            }
            putchar('\n');
        }
    }
}



/**********************************************
 **                Options                   **
 **********************************************/
static void help()
{
    puts(
        "Usage: compiler_examine [options] file.c\n"
        "\n"
        "Examine stages of compilation: source, tokens, AST, raw IR, IR after\n"
        "each optimization, assembly.\n"
        "\n"
        "  --all      Show code of prelude and headers too\n"
        "  -O0        Do not optimize (optimizations are enabled by default)\n"
        "  Other options are the ones of fcc: -I, -D, -U, -include, -std, ...\n"
        "\n"
        "Keys:\n"
        "  Left, Right (h, l)            Previous, next stage\n"
        "  1-9                           Stage by number\n"
        "  Up, Down (k, j)               Scroll by line\n"
        "  PageUp, PageDown (b, Space)   Scroll by page\n"
        "  Home, End (g, G)              Beginning, end of the stage\n"
        "  <, >                          Scroll long lines\n"
        "  q                             Quit"
    );
}

/* Options, which value may be the next argument. */
static bool has_separate_value(const char *arg)
{
    static const char *list[] = {
        "-I", "-D", "-U", "-o", "-x", "-L", "-l", "-T", "-u", "-z",
        "-MF", "-MT", "-MQ", "-include", "-imacros", "-isystem", "-iquote",
        "-idirafter", "-iprefix", "-isysroot", "-Xpreprocessor",
        "-Xassembler", "-Xlinker", "--param",
    };

    for (size_t i = 0; i < sizeof (list) / sizeof (*list); ++i) {
        if (!strcmp(arg, list[i])) {
            return 1;
        }
    }
    return 0;
}

static void parse_options(int argc, char *argv[])
{
    for (int i = 1; i < argc; ++i) {
        char *arg = argv[i];

        if (!strcmp(arg, "--help") || !strcmp(arg, "-h")) {
            help();
            exit(0);
        }
        if (!strcmp(arg, "--all")) {
            opts.all = 1;
            continue;
        }
        if (!strncmp(arg, "-O", 2)) {
            opts.optimize = strcmp(arg, "-O0") != 0;
            continue;
        }
        if (!strcmp(arg, "-fshort-wchar") || !strcmp(arg, "-fno-short-wchar")) {
            opts.short_wchar = !strcmp(arg, "-fshort-wchar");
        }
        if (arg[0] != '-') {
            if (opts.source) {
                weak_driver_fatal(prog, "only one file can be examined, got `%s` and `%s`", opts.source, arg);
            }
            opts.source = arg;
        }
        vector_push_back(opts.args, arg);
        if (has_separate_value(arg) && i + 1 < argc) {
            vector_push_back(opts.args, argv[++i]);
        }
    }

    if (!opts.source) {
        help();
        exit(1);
    }
}

int main(int argc, char *argv[])
{
    parse_options(argc, argv);

    bool ok = compile();

    if (isatty(STDIN_FILENO) && isatty(STDOUT_FILENO)) {
        /* Begin with the error, if there is one. */
        interact(ok ? 0 : stages.count - 1);
    } else {
        print_all();
    }
    return ok ? 0 : 1;
}
