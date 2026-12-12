/* compilation_view.c - Source | IR | disassembly listing. */

#include "back_end/view.h"
#include "back_end/back_end.h"
#include "back_end/emit.h"
#include "back_end/tools.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_dump.h"
#include "util/vector.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define VIEW_SRC_WIDTH 50
#define VIEW_IR_WIDTH  50
#define VIEW_ASM_WIDTH 64 /* Only used by separators. */

/* One disassembled instruction. */
struct view_asm {
    uint64_t off; /* Relative to the start of .text. */
    char     text[160];
};

/* One IR statement, or a function header if `header` is set. */
struct view_stmt {
    const char *fn;
    uint64_t    instr_idx;
    int         line;
    int         header;
    char       *text;
};

typedef vector_t(struct view_asm)  asm_vector_t;
typedef vector_t(struct view_stmt) stmt_vector_t;
typedef vector_t(char *)           line_vector_t;

static asm_vector_t  asms;
static stmt_vector_t stmts;
static line_vector_t lines;
static int           printed; /* Source lines already shown. */

/**********************************************
 **                 Input                    **
 **********************************************/
static void read_source(const char *path)
{
    FILE   *f   = fopen(path, "r");
    char   *buf = NULL;
    size_t  cap = 0;

    if (!f) {
        weak_fatal_error("Cannot open `%s`", path);
    }
    while (getline(&buf, &cap, f) >= 0) {
        buf[strcspn(buf, "\r\n")] = 0;
        vector_push_back(lines, strdup(buf));
    }
    free(buf);
    fclose(f);
}

/* Must run before code generation: the register allocator
   rewrites the IR, and `t0` would be printed as `#reg0`. */
static void snapshot_stmt(const char *fn, struct ir_node *node, int header)
{
    struct view_stmt s = {
        .fn        = fn,
        .instr_idx = node->instr_idx,
        .line      = node->line_no,
        .header    = header
    };
    size_t size = 0;

    if (!header) {
        FILE *mem = open_memstream(&s.text, &size);
        ir_dump_node(mem, node);
        fclose(mem);
        s.text[strcspn(s.text, "\n")] = 0;
    }
    vector_push_back(stmts, s);
}

static void snapshot_ir(struct ir_unit *unit)
{
    for (struct ir_node *it = unit->fn_decls; it; it = it->next) {
        struct ir_fn_decl *fn = it->ir;

        snapshot_stmt(fn->name, it, /*header=*/1);
        for (struct ir_node *n = fn->body; n; n = n->next) {
            snapshot_stmt(fn->name, n, /*header=*/0);
        }
    }
}

/* Instruction lines look like "  401000:\t48 83 c4 f0 \tadd ...",
   everything else objdump prints is skipped. */
static void disassemble(const char *elf)
{
    char     cmd[256];
    char     buf[512];
    uint64_t base  = 0;
    int      first = 1;

    snprintf(cmd, sizeof (cmd), "%s -D -j .text --insn-width=15 %s", __back_end_tool_objdump, elf);

    FILE *p = popen(cmd, "r");
    if (!p) {
        weak_fatal_error("Cannot run objdump");
    }
    while (fgets(buf, sizeof (buf), p)) {
        char *end   = NULL;
        uint64_t at = strtoull(buf, &end, 16);

        if (end == buf || end[0] != ':' || end[1] != '\t') {
            continue;
        }
        char *bytes = end + 2;
        char *insn  = strchr(bytes, '\t');
        if (!insn) {
            continue;
        }
        *insn++ = 0;
        insn[strcspn(insn, "\n")] = 0;

        int len = (int) strlen(bytes);
        while (len > 0 && bytes[len - 1] == ' ') {
            bytes[--len] = 0;
        }
        /* The first instruction is `_start` at offset 0. */
        if (first) {
            base  = at;
            first = 0;
        }
        struct view_asm a = { .off = at - base };
        snprintf(a.text, sizeof (a.text), "%-24s %s", bytes, insn);
        vector_push_back(asms, a);
    }
    if (pclose(p) != 0 || first) {
        weak_fatal_error("objdump failed");
    }
}

/**********************************************
 **                Output                    **
 **********************************************/

/* Prints exactly `width` columns, expanding tabs and truncating
   long text. ANSI color sequences take no space. */
static void put_column(const char *s, int width)
{
    int col = 0;

    for (; s && *s; ++s) {
        if (*s == '\033') {
            while (*s && *s != 'm') {
                putchar(*s++);
            }
            if (!*s) {
                break;
            }
            putchar('m');
        } else if (*s == '\t') {
            do {
                if (col < width) { putchar(' '); ++col; }
            } while (col % 4 && col < width);
        } else if (col < width) {
            putchar(*s);
            ++col;
        }
    }
    printf("\033[0m%*s", width - col, "");
}

static void put_row(const char *src, const char *ir, const char *as)
{
    put_column(src, VIEW_SRC_WIDTH);
    fputs(" | ", stdout);
    put_column(ir, VIEW_IR_WIDTH);
    printf(" | %s\n", as ? as : "");
}

static void put_dashes(int count)
{
    while (count-- > 0) {
        putchar('-');
    }
}

static void put_separator(void)
{
    put_dashes(VIEW_SRC_WIDTH);
    fputs("-+-", stdout);
    put_dashes(VIEW_IR_WIDTH);
    fputs("-+-", stdout);
    put_dashes(VIEW_ASM_WIDTH);
    putchar('\n');
}

static const char *source_line(int line)
{
    return line >= 1 && line <= (int) lines.count ? vector_at(lines, line - 1) : "";
}

/* Source lines which produced no code of their own. */
static void flush_source_before(int line)
{
    while (printed < line - 1 && printed < (int) lines.count) {
        put_row(source_line(++printed), "", "");
    }
}

/* Rows of one statement: source and IR go beside the first
   instruction, the rest of the instructions follow. */
static void put_block(int line, const char *ir, uint64_t from, uint64_t to)
{
    const char *src = "";
    int         row = 0;

    flush_source_before(line);
    if (line > printed) {
        src     = source_line(line);
        printed = line;
    }
    for (uint64_t i = 0; i < asms.count; ++i) {
        struct view_asm *a = &vector_at(asms, i);
        if (a->off < from || a->off >= to) {
            continue;
        }
        put_row(row ? "" : src, row ? "" : ir, a->text);
        ++row;
    }
    /* Statements without code, such as alloca, are not separated. */
    if (row) {
        put_separator();
    } else {
        put_row(src, ir, "");
    }
}

/* Finds the .text range of a map entry. */
static int find_range(
    const char             *fn,
    enum back_end_map_kind  kind,
    uint64_t                instr_idx,
    uint64_t               *from,
    uint64_t               *to
) {
    uint64_t count = 0;
    const struct back_end_map_entry *map = back_end_map(&count);

    /* The last entry is always BACK_END_MAP_END. */
    for (uint64_t i = 0; i + 1 < count; ++i) {
        if (map[i].kind == kind && !strcmp(map[i].fn, fn) &&
            (kind != BACK_END_MAP_INSTR || map[i].instr_idx == instr_idx)) {
            *from = map[i].off;
            *to   = map[i + 1].off;
            return 1;
        }
    }
    *from = *to = 0;
    return 0;
}

/* The epilogue row takes everything up to the next function,
   which normally is the closing brace. */
static void put_function_end(const char *fn, int next_line)
{
    uint64_t from = 0;
    uint64_t to   = 0;
    int      last = next_line > 0 ? next_line - 1 : (int) lines.count;

    while (last > printed && !*source_line(last)) {
        --last;
    }
    find_range(fn, BACK_END_MAP_EPILOGUE, 0, &from, &to);
    flush_source_before(last);
    put_block(last, "", from, to);
}

/* Line of the function header stmts[i]. If the node has none,
   assume it is right above the first line of the body. */
static int header_line(uint64_t i)
{
    int first = 0;

    if (vector_at(stmts, i).line) {
        return vector_at(stmts, i).line;
    }
    for (uint64_t j = i + 1; j < stmts.count && !vector_at(stmts, j).header; ++j) {
        int line = vector_at(stmts, j).line;

        if (line && (!first || line < first)) {
            first = line;
        }
    }
    return first > 1 ? first - 1 : first;
}

static void render(void)
{
    uint64_t    count = 0;
    uint64_t    from  = 0;
    uint64_t    to    = 0;
    const char *fn    = NULL;
    char        ir[512];

    const struct back_end_map_entry *map = back_end_map(&count);
    if (count) {
        put_block(0, "_start:", 0, map[0].off);
    }

    vector_foreach(stmts, i) {
        struct view_stmt *s = &vector_at(stmts, i);

        if (s->header) {
            if (fn) {
                put_function_end(fn, header_line(i));
                put_row("", "", "");
            }
            fn = s->fn;
            snprintf(ir, sizeof (ir), "fun %s():", fn);
            find_range(fn, BACK_END_MAP_PROLOGUE, 0, &from, &to);
            put_block(header_line(i), ir, from, to);
            continue;
        }
        /* Statements without code (alloca, dead code, a jump
           merged into a branch) get an empty range. */
        snprintf(ir, sizeof (ir), "%8lu: %s", (unsigned long) s->instr_idx, s->text);
        find_range(fn, BACK_END_MAP_INSTR, s->instr_idx, &from, &to);
        /* Only code moves the source forward: allocas are hoisted
           above the statements they were declared for. */
        put_block(from < to ? s->line : 0, ir, from, to);
    }
    if (fn) {
        put_function_end(fn, 0);
    }
}

void back_end_view(struct ir_unit *unit, const char *source_path)
{
    struct codegen_output output = {0};
    char elf[] = "/tmp/weak_view_XXXXXX";
    int  fd    = mkstemp(elf);

    if (fd < 0) {
        weak_fatal_error("Cannot create temporary file");
    }
    close(fd);

    read_source(source_path);
    snapshot_ir(unit);

    back_end_init(&output);
    back_end_gen(unit);
    back_end_emit(&output, elf);

    disassemble(elf);
    unlink(elf);
    render();
}
