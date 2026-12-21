/* parse.c - Syntax analyzer.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 *
 * Recursive descent parser of C11 (ISO/IEC 9899:2011, 6.5 - 6.9).
 *
 * Constructs, which have exact representation in AST, are lowered
 * to it right there:
 *
 *   - `p->x` becomes `(*p).x`,
 *   - `+x` becomes `x`, `-<literal>` becomes negative literal,
 *   - `typedef` and `enum` names are replaced with types and constants,
 *   - `int a, b;` becomes list of declarations,
 *   - array initializer becomes declaration followed by stores
 *     to all elements,
 *   - casts become ImplicitCastExpr,
 *   - `sizeof` and `_Alignof` become integers,
 *   - body of `if`, loops is always compound statement,
 *   - expression statement `a, b;` becomes `a; b;`.
 *
 * Constructs, whose semantics cannot be expressed by the rest
 * of compiler (unsigned types, unions, global variables, goto,
 * function pointers, ...), are reported as errors.
 *
 * As an extension, range-based for loop
 *
 *     for (int *it : array) { ... }
 *
 * is accepted. */

#include "front_end/ast/ast.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/lex.h"
#include "front_end/parse/parse.h"
#include "util/alloc.h"
#include "util/diagnostic.h"
#include "util/unreachable.h"
#include "util/vector.h"
#include <assert.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>

typedef vector_t(struct ast_node *) ast_array_t;

#define MAX_ARRAY_DIMS 16
/* Upper bound of stores, generated for array initializer. */
#define MAX_INIT_STORES 4096
/* Zeroed tail of one-dimensional array longer than this is
   initialized with a loop instead of separate stores. */
#define MAX_INIT_ZERO_UNROLL 16

static struct token *tok_begin;
static struct token *tok_end;
static struct token  tok_eof;
static uint32_t      loops_depth;
static uint32_t      switch_depth;
/* Counters of the generated names. Reset for each translation unit. */
static uint32_t      anon_struct_idx;
static uint32_t      init_idx;
/* __builtin_trap() is call of abort(), which is declared then. */
static bool          need_abort;
/* Source file of the last consumed token. Differs from
   the lexed one only for preprocessed input. */
static uint16_t      file_idx;
static char          file_name[4096];



/**********************************************
 **              Tokens                      **
 **********************************************/
static void track_file(struct token *t);

static struct token *peek_current()
{
    struct token *t = tok_begin < tok_end ? tok_begin : &tok_eof;
    track_file(t);
    return t;
}

static struct token *peek_ahead(uint32_t n)
{
    return tok_begin + n < tok_end ? tok_begin + n : &tok_eof;
}

/* Diagnostics refer to the file, which token came
   from according to preprocessor line markers. */
static void track_file(struct token *t)
{
    if (t->file_idx == file_idx || t->type == TOK_EOF)
        return;

    const char *name = lex_file_name(t->file_idx);

    file_idx = t->file_idx;
    if (!name)
        return;

    snprintf(file_name, sizeof (file_name), "%s", name);
    weak_set_source_filename(file_name);
    /* Source lines of preprocessed input don't match
       the original file. */
    weak_set_source_stream(NULL);
}

static struct token *peek_next()
{
    struct token *t = peek_current();
    track_file(t);
    if (tok_begin < tok_end)
        ++tok_begin;
    return t;
}

static bool is(enum token_type t)
{
    return peek_current()->type == t;
}

static bool is_char(char c)
{
    return tok_is(peek_current(), c);
}

static bool accept(enum token_type t)
{
    if (!is(t))
        return 0;
    peek_next();
    return 1;
}

static struct token *require_token(enum token_type t)
{
    struct token *curr_tok = peek_current();

    if (curr_tok->type != t)
        weak_compile_error(
            curr_tok->line_no,
            curr_tok->col_no,
            "Expected `%s`, got `%s`",
            tok_to_string(t), tok_to_string(curr_tok->type)
        );

    return peek_next();
}

static struct token *require_char(char c)
{
    return require_token(tok_char_to_tok(c));
}

noreturn static void unsupported(struct token *t, const char *what)
{
    weak_compile_error(t->line_no, t->col_no, "%s are not supported", what);
}



/**********************************************
 **              Types                       **
 **********************************************/
struct type {
    enum data_type  dt;
    /** Structure name. Owned by the holder of type. */
    char           *type_name;
    uint16_t        ptr_depth;
    uint16_t        dims_count;
    /** Size of each array dimension, outermost first.
        -1 means unspecified size (`int a[]`). */
    int32_t         dims[MAX_ARRAY_DIMS];
};

static void type_copy(struct type *to, const struct type *from)
{
    memcpy(to, from, sizeof (*to));
    to->type_name = from->type_name ? strdup(from->type_name) : NULL;
}

static void type_free(struct type *t)
{
    if (t->type_name)
        weak_free(t->type_name);
    t->type_name = NULL;
}

/* Size of type as it is represented by compiler. */
static int32_t type_size(struct type *t, struct token *loc)
{
    int32_t size = 0;

    if (t->ptr_depth > 0)
        size = 8;
    else switch (t->dt) {
    case D_T_INT:
    case D_T_CHAR:
    case D_T_FLOAT:
    case D_T_BOOL:
    case D_T_UCHAR:
    case D_T_SHORT:
    case D_T_USHORT:
    case D_T_UINT:
    case D_T_LONG:
    case D_T_ULONG: /* Fall through. */
        size = data_type_size[t->dt];
        break;
    case D_T_STRUCT:
        unsupported(loc, "Sizes of structures");
    default:
        weak_compile_error(
            loc->line_no, loc->col_no,
            "Size of incomplete type `%s` requested",
            data_type_to_string(t->dt)
        );
    }

    for (uint16_t i = 0; i < t->dims_count; ++i) {
        if (t->dims[i] < 0)
            weak_compile_error(
                loc->line_no, loc->col_no,
                "Size of array of unknown size requested"
            );
        size *= t->dims[i];
    }

    return size;
}



/**********************************************
 **              Identifiers                 **
 **********************************************/
/* Ordinary identifiers (C11, 6.2.3) are tracked to know
   what typedef names and enumeration constants mean and
   when they are hidden by declarations of inner scope. */
enum ident_kind {
    IDENT_OBJECT,
    IDENT_FUNCTION,
    IDENT_TYPEDEF,
    IDENT_ENUM_CONST
};

struct ident {
    char            *name;
    enum ident_kind  kind;
    /** Function has internal linkage. */
    bool             is_static;
    struct type      type;  /** Of typedef or object. */
    int32_t          value; /** Of enumeration constant. */
    uint32_t         depth;
};

static vector_t(struct ident) idents;
static uint32_t               scope_depth;

static void scope_start()
{
    ++scope_depth;
}

static void scope_end()
{
    while (idents.count > 0 && vector_back(idents).depth == scope_depth) {
        struct ident *id = &vector_back(idents);
        weak_free(id->name);
        type_free(&id->type);
        vector_pop_back(idents);
    }
    --scope_depth;
}

static struct ident *ident_lookup(const char *name)
{
    vector_foreach_back(idents, i) {
        struct ident *id = &vector_at(idents, i);
        if (!strcmp(id->name, name))
            return id;
    }
    return NULL;
}

static struct ident *ident_put(const char *name, enum ident_kind kind)
{
    struct ident id = {
        .name  = strdup(name),
        .kind  = kind,
        .depth = scope_depth
    };
    vector_push_back(idents, id);
    return &vector_back(idents);
}

static void ident_put_typed(const char *name, enum ident_kind kind, struct type *t)
{
    struct ident *id = ident_put(name, kind);
    type_copy(&id->type, t);
}

static bool is_typedef_name(struct token *t)
{
    if (t->type != TOK_SYMBOL)
        return 0;

    struct ident *id = ident_lookup(t->data);
    return id && id->kind == IDENT_TYPEDEF;
}



/**********************************************
 **              Literals                    **
 **********************************************/
static int hex_digit(char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

/* Decode escape sequences (C11, 6.4.4.4) of string or character
   literal body. Returns length of decoded string, which may
   contain '\0'. */
static uint64_t unescape(struct token *t, char *out)
{
    const char *in  = t->data;
    uint64_t    len = 0;

    while (*in) {
        if (*in != '\\') {
            out[len++] = *in++;
            continue;
        }
        ++in;
        switch (*in) {
        case 'n':  out[len++] = '\n'; ++in; break;
        case 't':  out[len++] = '\t'; ++in; break;
        case 'r':  out[len++] = '\r'; ++in; break;
        case 'a':  out[len++] = '\a'; ++in; break;
        case 'b':  out[len++] = '\b'; ++in; break;
        case 'f':  out[len++] = '\f'; ++in; break;
        case 'v':  out[len++] = '\v'; ++in; break;
        case '\\': out[len++] = '\\'; ++in; break;
        case '\'': out[len++] = '\''; ++in; break;
        case '"':  out[len++] = '"';  ++in; break;
        case '?':  out[len++] = '?';  ++in; break;
        case 'x': {
            int value = 0;
            int digits = 0;
            ++in;
            while (hex_digit(*in) >= 0) {
                value = value * 16 + hex_digit(*in++);
                ++digits;
            }
            if (digits == 0)
                weak_compile_error(t->line_no, t->col_no, "\\x used with no following hex digits");
            out[len++] = (char) value;
            break;
        }
        default:
            if (*in >= '0' && *in <= '7') {
                int value = 0;
                for (int i = 0; i < 3 && *in >= '0' && *in <= '7'; ++i)
                    value = value * 8 + (*in++ - '0');
                out[len++] = (char) value;
                break;
            }
            weak_compile_error(
                t->line_no, t->col_no,
                "Unknown escape sequence `\\%c`", *in
            );
        }
    }

    out[len] = '\0';
    return len;
}

/* Integer constant has the first type of the list, which can
   represent its value (C11, 6.4.4.1):

     no suffix, decimal       int, long
     no suffix, hex or octal  int, unsigned, long, unsigned long
     u                        unsigned, unsigned long
     l, ll, decimal           long
     l, ll, hex or octal      long, unsigned long
     ul, ull                  unsigned long

   Literal of other type than `int` is converted to its type. */
static struct ast_node *parse_int_literal(struct token *t)
{
    char *end = NULL;

    errno = 0;
    unsigned long long value = strtoull(t->data, &end, 0);

    /* Only suffix is allowed after number, which is checked by lexer. */
    if (end == t->data || (*end != '\0' && strchr("uUlL", *end) == NULL))
        weak_compile_error(t->line_no, t->col_no, "Invalid integer literal `%s`", t->data);

    if (errno == ERANGE)
        weak_compile_error(t->line_no, t->col_no, "Integer literal `%s` is too large", t->data);

    bool           is_unsigned = strchr(end, 'u') || strchr(end, 'U');
    bool           is_long     = strchr(end, 'l') || strchr(end, 'L');
    bool           decimal     = t->data[0] != '0' || t->data[1] == '\0';
    enum data_type dt          = D_T_ULONG;

    if (!is_unsigned && !is_long && value <= INT32_MAX)
        dt = D_T_INT;
    else if (is_unsigned && !is_long && value <= UINT32_MAX)
        dt = D_T_UINT;
    else if (!is_unsigned && !decimal && !is_long && value <= UINT32_MAX)
        dt = D_T_UINT;
    else if (!is_unsigned && value <= INT64_MAX)
        dt = D_T_LONG;

    struct ast_node *num = ast_int_init((int64_t) value, t->line_no, t->col_no);

    if (dt == D_T_INT)
        return num;

    return ast_implicit_cast_init(dt, num, t->line_no, t->col_no);
}

static struct ast_node *parse_string_literal()
{
    struct token *start = peek_current();
    char         *value = NULL;
    uint64_t      len   = 0;

    /* Adjacent string literals are concatenated (C11, 5.1.1.2). */
    while (is(TOK_STRING_LITERAL)) {
        struct token *t = peek_next();
        value = weak_realloc(value, len + strlen(t->data) + 1);
        len += unescape(t, value + len);
    }

    return ast_string_init(len, value, start->line_no, start->col_no);
}

static struct ast_node *parse_char_literal()
{
    struct token *t   = peek_next();
    char         *buf = weak_calloc(strlen(t->data) + 1, 1);
    uint64_t      len = unescape(t, buf);
    char          c   = buf[0];

    weak_free(buf);

    if (len != 1)
        unsupported(t, "Multi-character constants");

    return ast_char_init(c, t->line_no, t->col_no);
}



/**********************************************
 **         Constant expressions             **
 **********************************************/
static struct ast_node *parse_assignment();
static struct ast_node *parse_conditional();
static struct ast_node *parse_cast();
static struct ast_node *parse_unary();
static void             parse_stmt(ast_array_t *out);
static struct ast_node *parse_compound();

/* Evaluate integer constant expression (C11, 6.6).

   \return Whether expression is constant. */
static bool const_eval(struct ast_node *ast, int64_t *out)
{
    int64_t l = 0;
    int64_t r = 0;

    switch (ast->type) {
    case AST_INT:
        *out = ((struct ast_int *) ast->ast)->value;
        return 1;
    case AST_CHAR:
        *out = ((struct ast_char *) ast->ast)->value;
        return 1;
    case AST_BOOL:
        *out = ((struct ast_bool *) ast->ast)->value;
        return 1;
    case AST_IMPLICIT_CAST: {
        struct ast_implicit_cast *cast = ast->ast;
        if (!const_eval(cast->body, &l))
            return 0;
        if (cast->to == D_T_BOOL) {
            *out = l != 0;
            return 1;
        }
        if (!data_type_is_integral(cast->to))
            return 0;
        /* Truncation to size of type. */
        int bits = data_type_size[cast->to] * 8;
        if (bits < 64) {
            uint64_t mask = (1ULL << bits) - 1;
            uint64_t v    = (uint64_t) l & mask;
            if (!data_type_is_unsigned(cast->to) && (v >> (bits - 1)))
                v |= ~mask;
            l = (int64_t) v;
        }
        *out = l;
        return 1;
    }
    case AST_PREFIX_UNARY: {
        struct ast_unary *unary = ast->ast;
        if (!const_eval(unary->operand, &l))
            return 0;
        switch (unary->op) {
        case TOK_MINUS: *out = -l; return 1;
        case TOK_NOT:   *out = !l; return 1;
        case TOK_TILDE: *out = ~l; return 1;
        default:        return 0;
        }
    }
    case AST_CONDITIONAL: {
        struct ast_conditional *cond = ast->ast;
        if (!const_eval(cond->condition, &l))
            return 0;
        return const_eval(l ? cond->lhs : cond->rhs, out);
    }
    case AST_BINARY: {
        struct ast_binary *bin = ast->ast;
        if (!const_eval(bin->lhs, &l) || !const_eval(bin->rhs, &r))
            return 0;
        switch (bin->op) {
        case TOK_PLUS:    *out = l + r;  return 1;
        case TOK_MINUS:   *out = l - r;  return 1;
        case TOK_STAR:    *out = l * r;  return 1;
        case TOK_SLASH:
        case TOK_MOD:
            if (r == 0)
                weak_compile_error(ast->line_no, ast->col_no, "Division by zero in constant expression");
            *out = bin->op == TOK_SLASH ? l / r : l % r;
            return 1;
        case TOK_SHL:     *out = l << r; return 1;
        case TOK_SHR:     *out = l >> r; return 1;
        case TOK_LT:      *out = l < r;  return 1;
        case TOK_GT:      *out = l > r;  return 1;
        case TOK_LE:      *out = l <= r; return 1;
        case TOK_GE:      *out = l >= r; return 1;
        case TOK_EQ:      *out = l == r; return 1;
        case TOK_NEQ:     *out = l != r; return 1;
        case TOK_BIT_AND: *out = l & r;  return 1;
        case TOK_BIT_OR:  *out = l | r;  return 1;
        case TOK_XOR:     *out = l ^ r;  return 1;
        case TOK_AND:     *out = l && r; return 1;
        case TOK_OR:      *out = l || r; return 1;
        default:          return 0;
        }
    }
    default:
        return 0;
    }
}

static int32_t parse_const_expr()
{
    struct token    *start = peek_current();
    struct ast_node *expr  = parse_conditional();
    int64_t          value = 0;

    if (!const_eval(expr, &value))
        weak_compile_error(
            start->line_no, start->col_no,
            "Integer constant expression expected"
        );

    ast_node_cleanup(expr);
    return (int32_t) value;
}

/* _Static_assert ( constant-expression , string-literal ) ; */
static void parse_static_assert()
{
    struct token *start = require_token(TOK_STATIC_ASSERT);

    require_char('(');
    int32_t value = parse_const_expr();
    require_char(',');
    struct ast_node *msg = parse_string_literal();
    require_char(')');
    require_char(';');

    if (!value)
        weak_compile_error(
            start->line_no, start->col_no,
            "Static assertion failed: \"%s\"",
            ((struct ast_string *) msg->ast)->value
        );

    ast_node_cleanup(msg);
}



/**********************************************
 **              Declarations                **
 **********************************************/
struct decl_spec {
    struct type      type;
    bool             is_typedef;
    bool             is_static;
    bool             is_extern;
    bool             is_thread_local;
    /** Structure definition met in specifiers, like
        `struct s { int a; } var;`. */
    struct ast_node *struct_decl;
    uint16_t         line_no;
    uint16_t         col_no;
};

struct declarator {
    /** NULL for abstract declarator. */
    struct token    *name;
    uint16_t         ptr_depth;
    uint16_t         dims_count;
    int32_t          dims[MAX_ARRAY_DIMS];
    /** Location of each dimension size expression. */
    struct token    *dims_loc[MAX_ARRAY_DIMS];
    bool             is_fn;
    /** Function parameters. Compound of declarations. */
    struct ast_node *params;
};

static bool is_type_qualifier(enum token_type t)
{
    switch (t) {
    case TOK_CONST:
    case TOK_VOLATILE:
    case TOK_RESTRICT:
        return 1;
    default:
        return 0;
    }
}

/* Whether token starts declaration specifiers (C11, 6.7). */
static bool is_decl_start(struct token *t)
{
    switch (t->type) {
    case TOK_VOID:
    case TOK_CHAR:
    case TOK_SHORT:
    case TOK_INT:
    case TOK_LONG:
    case TOK_FLOAT:
    case TOK_DOUBLE:
    case TOK_SIGNED:
    case TOK_UNSIGNED:
    case TOK_BOOL:
    case TOK_COMPLEX:
    case TOK_IMAGINARY:
    case TOK_STRUCT:
    case TOK_UNION:
    case TOK_ENUM:
    case TOK_CONST:
    case TOK_VOLATILE:
    case TOK_RESTRICT:
    case TOK_ATOMIC:
    case TOK_TYPEDEF:
    case TOK_EXTERN:
    case TOK_STATIC:
    case TOK_THREAD_LOCAL:
    case TOK_AUTO:
    case TOK_REGISTER:
    case TOK_INLINE:
    case TOK_NORETURN:
    case TOK_ALIGNAS:
    case TOK_ATTRIBUTE:
    case TOK_EXTENSION:
    case TOK_BUILTIN_VA_LIST:
        return 1;
    case TOK_SYMBOL:
        return is_typedef_name(t);
    default:
        return 0;
    }
}

static void skip_parenthesized()
{
    uint32_t depth = 0;

    require_char('(');
    while (depth > 0 || !is_char(')')) {
        if (is(TOK_EOF))
            require_char(')');
        if (is_char('(')) ++depth;
        if (is_char(')')) --depth;
        peek_next();
    }
    require_char(')');
}

/* GNU attributes and asm labels, which have no effect:

     __attribute__ ((unused)) int x __asm__ ("y"); */
static void skip_gnu_attributes()
{
    while (is(TOK_ATTRIBUTE) || is(TOK_ASM)) {
        peek_next();
        while (is_type_qualifier(peek_current()->type))
            peek_next();
        skip_parenthesized();
    }
}

static void parse_declarator(struct declarator *d, bool abstract);
static void parse_decl_spec(struct decl_spec *spec);
static void decl_spec_free(struct decl_spec *spec);
static void type_of(struct type *out, struct decl_spec *spec, struct declarator *d);

static struct ast_node *make_decl(
    struct type     *t,
    struct token    *name,
    struct ast_node *body,
    struct token   **dims_loc,
    uint16_t         line_no,
    uint16_t         col_no
);

/* Fields of structure (C11, 6.7.2.1). */
static struct ast_node *parse_struct_body(struct token *start)
{
    ast_array_t decls = {0};

    require_char('{');

    while (!is_char('}')) {
        if (is(TOK_STATIC_ASSERT)) {
            parse_static_assert();
            continue;
        }

        struct decl_spec spec = {0};
        parse_decl_spec(&spec);

        if (spec.is_typedef || spec.is_static || spec.is_extern || spec.is_thread_local)
            weak_compile_error(spec.line_no, spec.col_no, "Storage class is not allowed for field");

        /* Nested structure declaration. */
        if (spec.struct_decl) {
            vector_push_back(decls, spec.struct_decl);
            spec.struct_decl = NULL;
        }

        if (accept(TOK_SEMICOLON)) {
            decl_spec_free(&spec);
            continue;
        }

        do {
            struct declarator d = {0};
            parse_declarator(&d, /*abstract=*/0);

            if (d.is_fn)
                weak_compile_error(d.name->line_no, d.name->col_no, "Field cannot be a function");

            if (is_char(':'))
                unsupported(peek_current(), "Bit fields");

            struct type t = {0};
            type_of(&t, &spec, &d);

            if (t.dims_count > 0 && t.dims[0] < 0)
                unsupported(d.name, "Flexible array members");

            vector_push_back(decls, make_decl(&t, d.name, NULL, d.dims_loc, spec.line_no, spec.col_no));
            type_free(&t);
        } while (accept(TOK_COMMA));

        require_char(';');
        decl_spec_free(&spec);
    }

    require_char('}');

    return ast_compound_init(decls.count, decls.data, start->line_no, start->col_no);
}

static void parse_struct_spec(struct decl_spec *spec)
{
    struct token *start = peek_next();

    if (start->type == TOK_UNION)
        unsupported(start, "Unions");

    skip_gnu_attributes();

    char *name = NULL;

    if (is(TOK_SYMBOL))
        name = strdup(peek_next()->data);

    if (is_char('{')) {
        if (!name) {
            char buf[64] = {0};
            snprintf(buf, sizeof (buf), "__anon_struct_%u", ++anon_struct_idx);
            name = strdup(buf);
        }
        struct ast_node *decls = parse_struct_body(start);
        skip_gnu_attributes();
        spec->struct_decl = ast_struct_decl_init(strdup(name), decls, start->line_no, start->col_no);
    } else if (!name) {
        weak_compile_error(start->line_no, start->col_no, "Structure name or body expected");
    }

    spec->type.dt = D_T_STRUCT;
    spec->type.type_name = name;
}

/* Enumeration constants are replaced with their values
   (C11, 6.7.2.2), so enum itself is just int. */
static void parse_enum_spec(struct decl_spec *spec)
{
    require_token(TOK_ENUM);

    bool has_name = accept(TOK_SYMBOL);

    if (is_char('{')) {
        int32_t value = 0;

        require_char('{');
        while (!is_char('}')) {
            struct token *name = require_token(TOK_SYMBOL);

            if (accept(TOK_ASSIGN))
                value = parse_const_expr();

            ident_put(name->data, IDENT_ENUM_CONST)->value = value++;

            if (!accept(TOK_COMMA))
                break;
        }
        require_char('}');
    } else if (!has_name) {
        struct token *t = peek_current();
        weak_compile_error(t->line_no, t->col_no, "Enumeration name or body expected");
    }

    spec->type.dt = D_T_INT;
}

/* Declaration specifiers (C11, 6.7).

   Supported types and their representation:
     void                              -> void
     char, signed char                 -> char
     unsigned char                     -> unsigned char
     short, unsigned short             -> short, unsigned short
     int, signed, unsigned             -> int, unsigned int
     long, long long and unsigned ones -> long, unsigned long
     float, double, long double        -> float
     _Bool                             -> bool
     struct                            -> struct
     enum                              -> int */
static void parse_decl_spec(struct decl_spec *spec)
{
    struct token *start = peek_current();

    uint32_t n_void     = 0;
    uint32_t n_char     = 0;
    uint32_t n_short    = 0;
    uint32_t n_int      = 0;
    uint32_t n_long     = 0;
    uint32_t n_float    = 0;
    uint32_t n_double   = 0;
    uint32_t n_signed   = 0;
    uint32_t n_bool     = 0;
    uint32_t n_unsigned = 0;
    uint32_t n_tagged   = 0; /* struct, enum or typedef name. */

    memset(spec, 0, sizeof (*spec));
    spec->line_no = start->line_no;
    spec->col_no  = start->col_no;

    while (1) {
        struct token *t = peek_current();

        switch (t->type) {
        case TOK_VOID:     ++n_void;   peek_next(); break;
        case TOK_CHAR:     ++n_char;   peek_next(); break;
        case TOK_SHORT:    ++n_short;  peek_next(); break;
        case TOK_INT:      ++n_int;    peek_next(); break;
        case TOK_LONG:     ++n_long;   peek_next(); break;
        case TOK_FLOAT:    ++n_float;  peek_next(); break;
        case TOK_DOUBLE:   ++n_double; peek_next(); break;
        case TOK_SIGNED:   ++n_signed; peek_next(); break;
        case TOK_BOOL:     ++n_bool;   peek_next(); break;
        case TOK_UNSIGNED: ++n_unsigned; peek_next(); break;
        case TOK_COMPLEX:
        case TOK_IMAGINARY: unsupported(t, "Complex types");
        case TOK_STRUCT:
        case TOK_UNION:
            ++n_tagged;
            parse_struct_spec(spec);
            break;
        case TOK_ENUM:
            ++n_tagged;
            parse_enum_spec(spec);
            break;
        case TOK_SYMBOL: {
            /* Typedef name is a type only if there is no
               other type in specifiers, otherwise this is
               declared name: `typedef int T; { float T; }`. */
            bool any = n_void || n_char || n_short || n_int || n_long
                    || n_float || n_double || n_signed || n_unsigned || n_bool || n_tagged;
            if (any || !is_typedef_name(t))
                goto out;
            ++n_tagged;
            type_copy(&spec->type, &ident_lookup(t->data)->type);
            peek_next();
            break;
        }
        case TOK_CONST:
        case TOK_VOLATILE:
        case TOK_RESTRICT:
        case TOK_INLINE:
        case TOK_NORETURN:
        case TOK_AUTO:
        case TOK_REGISTER: /* Fall through. */
            /* Have no effect on generated code. */
            peek_next();
            break;
        case TOK_ATOMIC:
            if (tok_is(peek_ahead(1), '('))
                unsupported(t, "Atomic type specifiers");
            peek_next();
            break;
        case TOK_ALIGNAS:
            peek_next();
            skip_parenthesized();
            break;
        case TOK_ATTRIBUTE:
        case TOK_ASM:
            skip_gnu_attributes();
            break;
        case TOK_EXTENSION:
            peek_next();
            break;
        case TOK_BUILTIN_VA_LIST:
            /* \todo Object of va_list type is not supported yet,
                     but parameters are pointers anyway. */
            ++n_tagged;
            spec->type.dt = D_T_VOID;
            spec->type.ptr_depth = 1;
            peek_next();
            break;
        case TOK_TYPEDEF:      spec->is_typedef      = 1; peek_next(); break;
        case TOK_STATIC:       spec->is_static       = 1; peek_next(); break;
        case TOK_EXTERN:       spec->is_extern       = 1; peek_next(); break;
        case TOK_THREAD_LOCAL: spec->is_thread_local = 1; peek_next(); break;
        default:
            goto out;
        }
    }

out:;
    /* `long double` is floating point type. */
    bool     long_double = n_double && n_long == 1;
    uint32_t n_kinds = !!n_void + !!(n_char || n_short || n_int || (n_long && !long_double) || n_signed || n_unsigned)
                     + !!(n_float || n_double) + !!n_bool + n_tagged;
    bool invalid = n_kinds > 1;

    invalid |= n_void > 1 || n_char > 1 || n_short > 1 || n_int > 1 || n_long > 2;
    invalid |= n_float > 1 || n_double > 1 || n_signed > 1 || n_bool > 1;
    invalid |= n_unsigned > 1 || (n_unsigned && n_signed);
    invalid |= n_char && (n_short || n_long || n_int);
    invalid |= n_short && n_long;
    invalid |= n_float && (n_double || n_long);
    invalid |= long_double && (n_short || n_int || n_signed || n_unsigned);

    if (invalid)
        weak_compile_error(start->line_no, start->col_no, "Invalid combination of type specifiers");

    if (n_kinds == 0)
        weak_compile_error(start->line_no, start->col_no, "Type specifier expected, got `%s`",
            tok_to_string(peek_current()->type));

    if (n_void)                                         spec->type.dt = D_T_VOID;
    if (n_char)                                         spec->type.dt = n_unsigned ? D_T_UCHAR  : D_T_CHAR;
    else if (n_short)                                   spec->type.dt = n_unsigned ? D_T_USHORT : D_T_SHORT;
    else if (n_long && !long_double)                    spec->type.dt = n_unsigned ? D_T_ULONG  : D_T_LONG;
    else if (n_int || n_signed || n_unsigned)           spec->type.dt = n_unsigned ? D_T_UINT   : D_T_INT;
    if (n_float || n_double)                            spec->type.dt = D_T_FLOAT;
    if (n_bool)                                         spec->type.dt = D_T_BOOL;
}

static void decl_spec_free(struct decl_spec *spec)
{
    type_free(&spec->type);
    ast_node_cleanup(spec->struct_decl);
    spec->struct_decl = NULL;
}

static struct ast_node *parse_params();

/* Declarator (C11, 6.7.6). Abstract declarator have no name. */
static void parse_declarator(struct declarator *d, bool abstract)
{
    memset(d, 0, sizeof (*d));

    skip_gnu_attributes();

    while (accept(TOK_STAR)) {
        ++d->ptr_depth;
        while (is_type_qualifier(peek_current()->type) || is(TOK_ATOMIC) || is(TOK_ATTRIBUTE)) {
            if (is(TOK_ATTRIBUTE))
                skip_gnu_attributes();
            else
                peek_next();
        }
    }

    struct token *t = peek_current();

    if (tok_is(t, '(') && (tok_is(peek_ahead(1), '*') || tok_is(peek_ahead(1), '(')))
        unsupported(t, "Function pointers and parenthesized declarators");

    if (t->type == TOK_SYMBOL && !(abstract && is_typedef_name(t)))
        d->name = peek_next();
    else if (!abstract)
        weak_compile_error(t->line_no, t->col_no, "Identifier expected, got `%s`", tok_to_string(t->type));

    while (1) {
        t = peek_current();

        if (tok_is(t, '[')) {
            if (d->is_fn)
                weak_compile_error(t->line_no, t->col_no, "Function cannot return array");
            if (d->dims_count == MAX_ARRAY_DIMS)
                weak_compile_error(t->line_no, t->col_no, "Too many array dimensions");

            peek_next();
            while (is_type_qualifier(peek_current()->type) || is(TOK_STATIC))
                peek_next();

            struct token *size_tok = peek_current();
            int32_t       size     = -1;

            if (!is_char(']')) {
                size = parse_const_expr();
                if (size <= 0)
                    weak_compile_error(size_tok->line_no, size_tok->col_no, "Array size must be positive");
            } else if (d->dims_count > 0) {
                weak_compile_error(t->line_no, t->col_no, "Only first array dimension may be omitted");
            }

            d->dims_loc[d->dims_count] = size_tok;
            d->dims[d->dims_count++] = size;
            require_char(']');
            continue;
        }

        if (tok_is(t, '(')) {
            if (d->is_fn)
                weak_compile_error(t->line_no, t->col_no, "Function cannot return function");
            if (d->dims_count > 0)
                weak_compile_error(t->line_no, t->col_no, "Array of functions declared");

            peek_next();
            d->is_fn = 1;
            d->params = parse_params();
            require_char(')');
            continue;
        }

        if (is(TOK_ATTRIBUTE) || is(TOK_ASM)) {
            skip_gnu_attributes();
            continue;
        }

        break;
    }
}

/* Type of declared entity: specifiers + declarator. */
static void type_of(struct type *out, struct decl_spec *spec, struct declarator *d)
{
    type_copy(out, &spec->type);

    out->ptr_depth += d->ptr_depth;

    /* Declarator dimensions are outer to the dimensions
       of typedef'ed array type. */
    if (out->dims_count + d->dims_count > MAX_ARRAY_DIMS)
        weak_compile_error(spec->line_no, spec->col_no, "Too many array dimensions");

    memmove(out->dims + d->dims_count, out->dims, out->dims_count * sizeof (int32_t));
    memcpy(out->dims, d->dims, d->dims_count * sizeof (int32_t));
    out->dims_count += d->dims_count;
}

/* Type name (C11, 6.7.7), used in casts, sizeof and _Alignof. */
static void parse_type_name(struct type *out)
{
    struct decl_spec  spec = {0};
    struct declarator d    = {0};

    parse_decl_spec(&spec);

    if (spec.is_typedef || spec.is_static || spec.is_extern || spec.is_thread_local)
        weak_compile_error(spec.line_no, spec.col_no, "Storage class is not allowed in type name");

    parse_declarator(&d, /*abstract=*/1);

    if (d.name)
        weak_compile_error(d.name->line_no, d.name->col_no, "Unexpected identifier in type name");
    if (d.is_fn)
        unsupported(peek_current(), "Function types in type names");

    type_of(out, &spec, &d);
    decl_spec_free(&spec);
}

static struct ast_node *make_decl(
    struct type     *t,
    struct token    *name,
    struct ast_node *body,
    struct token   **dims_loc,
    uint16_t         line_no,
    uint16_t         col_no
) {
    char *type_name = t->type_name ? strdup(t->type_name) : NULL;

    if (t->dims_count == 0)
        return ast_var_decl_init(t->dt, strdup(name->data), type_name, t->ptr_depth, body, line_no, col_no);

    ast_array_t arity = {0};

    for (uint16_t i = 0; i < t->dims_count; ++i) {
        assert(t->dims[i] > 0);
        /* Dimensions of typedef'ed arrays have no location
           in declarator. */
        struct token *loc = dims_loc && dims_loc[i] ? dims_loc[i] : NULL;
        vector_push_back(arity, ast_int_init(
            t->dims[i],
            loc ? loc->line_no : line_no,
            loc ? loc->col_no  : col_no
        ));
    }

    return ast_array_decl_init(
        t->dt,
        strdup(name->data),
        type_name,
        ast_compound_init(arity.count, arity.data, line_no, col_no),
        t->ptr_depth,
        body,
        line_no,
        col_no
    );
}

/* Parameter list (C11, 6.7.6.3). Array parameter is
   adjusted to pointer. */
static struct ast_node *parse_params()
{
    ast_array_t list = {0};

    /* `f(void)` has no parameters. */
    if (is(TOK_VOID) && tok_is(peek_ahead(1), ')'))
        peek_next();

    while (!is_char(')')) {
        if (is(TOK_ELLIPSIS))
            unsupported(peek_current(), "Variadic functions");

        struct decl_spec  spec = {0};
        struct declarator d    = {0};

        parse_decl_spec(&spec);

        if (spec.is_typedef || spec.is_static || spec.is_extern || spec.is_thread_local)
            weak_compile_error(spec.line_no, spec.col_no, "Storage class is not allowed for parameter");

        if (spec.struct_decl)
            weak_compile_error(spec.line_no, spec.col_no, "Structure cannot be defined in parameter list");

        parse_declarator(&d, /*abstract=*/1);

        if (d.is_fn)
            unsupported(d.name ? d.name : peek_current(), "Function parameters");

        struct type t = {0};
        type_of(&t, &spec, &d);

        if (t.dims_count > 1)
            unsupported(d.name ? d.name : peek_current(), "Multidimensional array parameters");

        if (t.dims_count == 1) {
            t.dims_count = 0;
            ++t.ptr_depth;
        }

        if (t.dt == D_T_VOID && t.ptr_depth == 0)
            weak_compile_error(spec.line_no, spec.col_no, "Parameter has incomplete type `void`");

        /* Parameters of prototype may be unnamed. */
        struct token unnamed = { .data = "" };
        vector_push_back(list, make_decl(&t, d.name ? d.name : &unnamed, NULL, NULL, spec.line_no, spec.col_no));

        type_free(&t);
        decl_spec_free(&spec);

        if (!accept(TOK_COMMA))
            break;
    }

    return ast_compound_init(
        list.count,
        list.data,
        peek_current()->line_no,
        peek_current()->col_no
    );
}



/**********************************************
 **              Initializers                **
 **********************************************/
struct init_elem {
    uint64_t         idx; /* Row-major index of element. */
    struct ast_node *value;
};

typedef vector_t(struct init_elem) init_list_t;

static uint64_t elements_count(struct type *t, uint16_t from_dim)
{
    uint64_t count = 1;
    for (uint16_t i = from_dim; i < t->dims_count; ++i)
        count *= t->dims[i];
    return count;
}

/* Initializer list of array (C11, 6.7.9). Nested braces
   initialize subarrays, scalars are assigned to elements in
   order (braces may be omitted).

   \param dim   Dimension initialized by this list.
   \param first Index of first element covered by this list.
   \param pos   Index of next initialized element. */
static void parse_array_init_list(
    init_list_t *list,
    struct type *t,
    uint16_t     dim,
    uint64_t     first,
    uint64_t    *pos
) {
    struct token *start = require_char('{');
    uint64_t      span  = dim == 0 && t->dims[0] < 0
                        ? UINT64_MAX
                        : elements_count(t, dim);

    *pos = first;

    while (!is_char('}')) {
        struct token *t_curr = peek_current();

        if (is_char('[') || is_char('.'))
            unsupported(t_curr, "Designated initializers");

        if (*pos - first >= span)
            weak_compile_error(t_curr->line_no, t_curr->col_no, "Excess elements in array initializer");

        if (is_char('{')) {
            if (dim + 1 >= t->dims_count)
                weak_compile_error(t_curr->line_no, t_curr->col_no, "Braces around scalar initializer");

            /* Subarray starts from the next boundary. */
            uint64_t sub  = elements_count(t, dim + 1);
            uint64_t from = first + ((*pos - first + sub - 1) / sub) * sub;
            uint64_t end  = 0;

            parse_array_init_list(list, t, dim + 1, from, &end);
            *pos = from + sub;
        } else {
            struct init_elem e = { .idx = (*pos)++, .value = parse_assignment() };
            vector_push_back(*list, e);
        }

        if (!accept(TOK_COMMA))
            break;
    }

    if (dim == 0 && first == 0 && span == UINT64_MAX && *pos == 0)
        weak_compile_error(start->line_no, start->col_no, "Zero-size array");

    require_char('}');
}

static struct ast_node *zero_of(enum data_type dt, uint16_t line_no, uint16_t col_no)
{
    switch (dt) {
    case D_T_CHAR:  return ast_char_init(0, line_no, col_no);
    case D_T_FLOAT: return ast_float_init(0.0, line_no, col_no);
    case D_T_BOOL:  return ast_bool_init(0, line_no, col_no);
    default:        return ast_int_init(0, line_no, col_no);
    }
}

/* name[i1][i2]...[iN] = value */
static struct ast_node *make_elem_store(
    struct type     *t,
    const char      *name,
    uint64_t         idx,
    struct ast_node *value,
    uint16_t         line_no,
    uint16_t         col_no
) {
    ast_array_t indices = {0};

    vector_push_back(indices, NULL);
    for (uint16_t i = 1; i < t->dims_count; ++i)
        vector_push_back(indices, NULL);

    for (int32_t i = t->dims_count - 1; i >= 0; --i) {
        vector_at(indices, i) = ast_int_init(idx % t->dims[i], line_no, col_no);
        idx /= t->dims[i];
    }

    return ast_binary_init(
        TOK_ASSIGN,
        ast_array_access_init(
            strdup(name),
            ast_compound_init(indices.count, indices.data, line_no, col_no),
            line_no,
            col_no
        ),
        value,
        line_no,
        col_no
    );
}

/* for (int __init_iN = from; __init_iN < to; ++__init_iN) {
       name[__init_iN] = 0;
   } */
static struct ast_node *make_zero_loop(
    struct type *t,
    const char  *name,
    uint64_t     from,
    uint64_t     to,
    uint16_t     line_no,
    uint16_t     col_no
) {
    char i[64] = {0};
    snprintf(i, sizeof (i), "__init_i%u", ++init_idx);

    struct ast_node **idx = weak_calloc(1, sizeof (struct ast_node *));
    idx[0] = ast_sym_init(strdup(i), line_no, col_no);

    struct ast_node **body = weak_calloc(1, sizeof (struct ast_node *));
    body[0] = ast_binary_init(
        TOK_ASSIGN,
        ast_array_access_init(strdup(name), ast_compound_init(1, idx, line_no, col_no), line_no, col_no),
        zero_of(t->dt, line_no, col_no),
        line_no,
        col_no
    );

    return ast_for_init(
        ast_var_decl_init(D_T_INT, strdup(i), NULL, 0, ast_int_init(from, line_no, col_no), line_no, col_no),
        ast_binary_init(TOK_LT, ast_sym_init(strdup(i), line_no, col_no), ast_int_init(to, line_no, col_no), line_no, col_no),
        ast_unary_init(AST_PREFIX_UNARY, TOK_INC, ast_sym_init(strdup(i), line_no, col_no), line_no, col_no),
        ast_compound_init(1, body, line_no, col_no),
        line_no,
        col_no
    );
}

/* Declaration of array with initializer becomes declaration
   followed by stores to all elements:

     int a[4] = { 1, 2 };

   is

     int a[4];
     a[0] = 1;
     a[1] = 2;
     a[2] = 0;
     a[3] = 0;                                                     */
/* Values of array initializer, size of array of unknown
   size is set according to it. */
static void parse_array_init_values(struct type *t, init_list_t *out)
{
    struct token *start = peek_current();
    init_list_t   list  = {0};
    uint64_t      count = 0;

    if (t->ptr_depth == 0 && t->dt == D_T_STRUCT)
        unsupported(start, "Initializers of structure arrays");

    if (is(TOK_STRING_LITERAL) && t->dt == D_T_CHAR && t->ptr_depth == 0 && t->dims_count == 1) {
        /* char s[] = "...". */
        struct ast_node   *ast = parse_string_literal();
        struct ast_string *str = ast->ast;

        for (uint64_t i = 0; i <= str->len; ++i) {
            struct init_elem e = { .idx = i, .value = ast_char_init(str->value[i], ast->line_no, ast->col_no) };
            vector_push_back(list, e);
        }
        count = str->len + 1;
        ast_node_cleanup(ast);

        if (t->dims[0] < 0)
            t->dims[0] = count;
        /* Terminating '\0' may not fit (C11, 6.7.9.14). */
        else if (count == (uint64_t) t->dims[0] + 1)
            ast_node_cleanup(vector_at(list, --list.count).value);
        else if (count > (uint64_t) t->dims[0])
            weak_compile_error(start->line_no, start->col_no, "Initializer string is too long");
    } else if (is_char('{')) {
        parse_array_init_list(&list, t, 0, 0, &count);
        if (t->dims[0] < 0) {
            uint64_t sub = elements_count(t, 1);
            t->dims[0] = (count + sub - 1) / sub;
        }
    } else {
        weak_compile_error(start->line_no, start->col_no, "Array initializer must be an initializer list");
    }

    *out = list;
}

static void parse_array_init(
    ast_array_t     *out,
    struct type     *t,
    struct token    *name,
    struct token   **dims_loc,
    uint16_t         line_no,
    uint16_t         col_no
) {
    struct token *start = peek_current();
    init_list_t   list  = {0};

    parse_array_init_values(t, &list);

    uint64_t total = elements_count(t, 0);

    vector_push_back(*out, make_decl(t, name, NULL, dims_loc, line_no, col_no));

    /* Initialized elements, the rest is zeroed. */
    bool    *inited = weak_calloc(total, sizeof (bool));
    uint64_t stores = 0;

    vector_foreach(list, i) {
        struct init_elem *e = &vector_at(list, i);
        inited[e->idx] = 1;
        vector_push_back(*out, make_elem_store(t, name->data, e->idx, e->value, e->value->line_no, e->value->col_no));
        ++stores;
    }

    uint64_t tail = total;
    while (tail > 0 && !inited[tail - 1])
        --tail;

    for (uint64_t i = 0; i < total; ++i) {
        if (inited[i])
            continue;

        if (t->ptr_depth > 0)
            unsupported(start, "Implicitly zeroed pointer arrays");

        if (t->dims_count == 1 && i == tail && total - tail > MAX_INIT_ZERO_UNROLL) {
            vector_push_back(*out, make_zero_loop(t, name->data, tail, total, line_no, col_no));
            break;
        }

        vector_push_back(*out, make_elem_store(t, name->data, i, zero_of(t->dt, line_no, col_no), line_no, col_no));

        if (++stores > MAX_INIT_STORES)
            weak_compile_error(start->line_no, start->col_no, "Array initializer is too large");
    }

    weak_free(inited);
    vector_free(list);
}

/* Elements of array with static storage, in row-major order
   up to the last initialized one. Not initialized elements
   are zero. */
static struct ast_node *make_static_array_body(struct type *t, init_list_t *list, struct token *loc)
{
    uint64_t size = 0;

    vector_foreach(*list, i)
        if (vector_at(*list, i).idx + 1 > size)
            size = vector_at(*list, i).idx + 1;

    struct ast_node **elems = weak_calloc(size ? size : 1, sizeof (struct ast_node *));

    vector_foreach(*list, i)
        elems[vector_at(*list, i).idx] = vector_at(*list, i).value;

    for (uint64_t i = 0; i < size; ++i)
        if (!elems[i])
            elems[i] = zero_of(t->ptr_depth ? D_T_INT : t->dt, loc->line_no, loc->col_no);

    vector_free(*list);
    return ast_compound_init(size, elems, loc->line_no, loc->col_no);
}

static struct ast_node *parse_scalar_init();

static void set_storage(struct ast_node *decl, enum ast_storage_class storage)
{
    if (decl->type == AST_VAR_DECL)
        ((struct ast_var_decl *) decl->ast)->storage = storage;
    else
        ((struct ast_array_decl *) decl->ast)->storage = storage;
}

/* Object with static storage: file scope object, static local
   or declaration of object defined elsewhere. Initializer is
   kept in the declaration, see make_static_array_body(). */
static struct ast_node *parse_static_object(
    struct decl_spec       *spec,
    struct declarator      *d,
    struct type            *t,
    enum ast_storage_class  storage,
    bool                    file_scope
) {
    struct ast_node *body = NULL;

    if (t->dt == D_T_VOID && t->ptr_depth == 0)
        weak_compile_error(d->name->line_no, d->name->col_no, "Variable `%s` has incomplete type `void`", d->name->data);
    if (t->dt == D_T_STRUCT && t->ptr_depth == 0)
        unsupported(d->name, "Structure objects with static storage");

    if (accept(TOK_ASSIGN)) {
        if (storage == AST_STORAGE_EXTERN && !file_scope)
            weak_compile_error(d->name->line_no, d->name->col_no, "Block scope extern declaration with initializer");
        /* extern int x = 1; is a definition. */
        if (storage == AST_STORAGE_EXTERN)
            storage = AST_STORAGE_GLOBAL;

        struct token *loc = peek_current();
        if (t->dims_count > 0) {
            init_list_t list = {0};
            parse_array_init_values(t, &list);
            body = make_static_array_body(t, &list, loc);
        } else {
            body = parse_scalar_init();
        }
    }

    /* Declaration of array of unknown size, defined elsewhere. */
    if (t->dims_count > 0 && t->dims[0] < 0) {
        if (storage != AST_STORAGE_EXTERN)
            weak_compile_error(d->name->line_no, d->name->col_no, "Array `%s` has unknown size", d->name->data);
        t->dims[0] = 1;
    }

    struct ast_node *decl = make_decl(t, d->name, body, d->dims_loc, spec->line_no, spec->col_no);
    set_storage(decl, storage);
    return decl;
}

/* Initializer of scalar: `= expr` or `= { expr }`. */
static struct ast_node *parse_scalar_init()
{
    if (!is_char('{'))
        return parse_assignment();

    struct token    *start = require_char('{');
    struct ast_node *value = parse_assignment();

    accept(TOK_COMMA);
    if (!is_char('}'))
        weak_compile_error(start->line_no, start->col_no, "Excess elements in scalar initializer");
    require_char('}');

    return value;
}



/**********************************************
 **         Local declarations               **
 **********************************************/
/* Declaration inside function (C11, 6.7). Each declarator
   becomes separate statement. */
static void parse_local_decl(ast_array_t *out)
{
    struct decl_spec spec = {0};

    parse_decl_spec(&spec);

    if (spec.struct_decl) {
        vector_push_back(*out, spec.struct_decl);
        spec.struct_decl = NULL;
    }

    if (accept(TOK_SEMICOLON)) {
        decl_spec_free(&spec);
        return;
    }

    do {
        struct declarator d = {0};
        struct type       t = {0};

        parse_declarator(&d, /*abstract=*/0);
        type_of(&t, &spec, &d);

        if (spec.is_typedef) {
            if (d.is_fn)
                unsupported(d.name, "Function typedefs");
            ident_put_typed(d.name->data, IDENT_TYPEDEF, &t);
            type_free(&t);
            continue;
        }

        if (d.is_fn && is_char('{'))
            unsupported(d.name, "Nested functions");
        if (d.is_fn)
            unsupported(d.name, "Block scope function declarations");
        if (spec.is_thread_local)
            unsupported(d.name, "Thread-local variables");

        if (spec.is_static || spec.is_extern) {
            ident_put_typed(d.name->data, IDENT_OBJECT, &t);
            vector_push_back(*out, parse_static_object(
                &spec, &d, &t,
                spec.is_static ? AST_STORAGE_STATIC : AST_STORAGE_EXTERN,
                /*file_scope=*/0
            ));
            struct ident *id = ident_lookup(d.name->data);
            type_free(&id->type);
            type_copy(&id->type, &t);
            type_free(&t);
            continue;
        }
        if (t.dt == D_T_VOID && t.ptr_depth == 0)
            weak_compile_error(d.name->line_no, d.name->col_no, "Variable `%s` has incomplete type `void`", d.name->data);

        ident_put_typed(d.name->data, IDENT_OBJECT, &t);

        if (t.dims_count > 0) {
            if (accept(TOK_ASSIGN)) {
                parse_array_init(out, &t, d.name, d.dims_loc, spec.line_no, spec.col_no);
                /* Size could be derived from initializer. */
                struct ident *id = ident_lookup(d.name->data);
                type_free(&id->type);
                type_copy(&id->type, &t);
            } else {
                if (t.dims[0] < 0)
                    weak_compile_error(d.name->line_no, d.name->col_no, "Array `%s` has unknown size", d.name->data);
                vector_push_back(*out, make_decl(&t, d.name, NULL, d.dims_loc, spec.line_no, spec.col_no));
            }
        } else {
            struct ast_node *body = NULL;

            if (accept(TOK_ASSIGN)) {
                if (t.dt == D_T_STRUCT && t.ptr_depth == 0)
                    unsupported(d.name, "Structure initializers");
                body = parse_scalar_init();
            }

            vector_push_back(*out, make_decl(&t, d.name, body, NULL, spec.line_no, spec.col_no));
        }

        type_free(&t);
    } while (accept(TOK_COMMA));

    require_char(';');
    decl_spec_free(&spec);
}



/**********************************************
 **              Expressions                 **
 **********************************************/
noreturn static void comma_unsupported()
{
    unsupported(peek_current(), "Comma operators in this context");
}

/* Expression without comma operator. */
static struct ast_node *parse_expr()
{
    struct ast_node *expr = parse_assignment();

    if (is_char(','))
        comma_unsupported();

    return expr;
}

/* Comma separated expressions, whose values are discarded:
   expression statement, for loop initializer and increment. */
static void parse_expr_list(ast_array_t *out)
{
    do {
        vector_push_back(*out, parse_assignment());
    } while (accept(TOK_COMMA));
}

static struct ast_node *make_cast(struct type *t, struct ast_node *operand, struct token *loc)
{
    if (t->dims_count > 0)
        weak_compile_error(loc->line_no, loc->col_no, "Cast to array type");

    if (t->ptr_depth > 0)
        unsupported(loc, "Pointer casts");

    switch (t->dt) {
    case D_T_VOID:
        /* (void) expr. Value is just discarded. */
        return operand;
    case D_T_STRUCT:
        weak_compile_error(loc->line_no, loc->col_no, "Cast to structure type");
    default:
        return ast_implicit_cast_init(t->dt, operand, loc->line_no, loc->col_no);
    }
}

/* Type of expression for sizeof. Only expressions, whose
   type is known without semantic analysis, are supported. */
static bool sizeof_expr_type(struct ast_node *ast, struct type *out)
{
    memset(out, 0, sizeof (*out));

    switch (ast->type) {
    case AST_INT:   out->dt = D_T_INT;   return 1;
    case AST_CHAR:  out->dt = D_T_INT;   return 1; /* Character constant is int. */
    case AST_FLOAT: out->dt = D_T_FLOAT; return 1;
    case AST_BOOL:  out->dt = D_T_BOOL;  return 1;
    case AST_STRING: {
        out->dt = D_T_CHAR;
        out->dims_count = 1;
        out->dims[0] = ((struct ast_string *) ast->ast)->len + 1;
        return 1;
    }
    case AST_SYMBOL: {
        struct ident *id = ident_lookup(((struct ast_sym *) ast->ast)->value);
        if (!id || id->kind != IDENT_OBJECT)
            return 0;
        memcpy(out, &id->type, sizeof (*out));
        out->type_name = NULL;
        return 1;
    }
    case AST_ARRAY_ACCESS: {
        struct ast_array_access *access = ast->ast;
        struct ast_compound     *idxs   = access->indices->ast;
        struct ident            *id     = ident_lookup(access->name);
        if (!id || id->kind != IDENT_OBJECT)
            return 0;
        memcpy(out, &id->type, sizeof (*out));
        out->type_name = NULL;
        for (uint64_t i = 0; i < idxs->size; ++i) {
            if (out->dims_count > 0) {
                memmove(out->dims, out->dims + 1, --out->dims_count * sizeof (int32_t));
            } else if (out->ptr_depth > 0) {
                --out->ptr_depth;
            } else {
                return 0;
            }
        }
        return 1;
    }
    case AST_PREFIX_UNARY: {
        struct ast_unary *unary = ast->ast;
        if (!sizeof_expr_type(unary->operand, out))
            return 0;
        switch (unary->op) {
        case TOK_STAR:
            if (out->dims_count > 0)
                memmove(out->dims, out->dims + 1, --out->dims_count * sizeof (int32_t));
            else if (out->ptr_depth > 0)
                --out->ptr_depth;
            else
                return 0;
            return 1;
        case TOK_BIT_AND:
            if (out->dims_count > 0)
                return 0;
            ++out->ptr_depth;
            return 1;
        default:
            return 0;
        }
    }
    case AST_IMPLICIT_CAST:
        out->dt = ((struct ast_implicit_cast *) ast->ast)->to;
        return 1;
    default:
        return 0;
    }
}

static struct ast_node *parse_sizeof()
{
    struct token *start = peek_next();
    struct type   t     = {0};

    if (start->type == TOK_ALIGNOF || (is_char('(') && is_decl_start(peek_ahead(1)))) {
        require_char('(');
        parse_type_name(&t);
        require_char(')');
    } else {
        struct ast_node *expr = parse_unary();
        bool             ok   = sizeof_expr_type(expr, &t);

        ast_node_cleanup(expr);
        if (!ok)
            unsupported(start, "Sizes of expressions, whose type is not known before semantic analysis,");
    }

    /* Alignment of array is alignment of its element. */
    if (start->type == TOK_ALIGNOF)
        t.dims_count = 0;

    int32_t size = type_size(&t, start);
    type_free(&t);

    return ast_int_init(size, start->line_no, start->col_no);
}

static struct ast_node *parse_primary()
{
    struct token *t = peek_current();

    switch (t->type) {
    case TOK_SYMBOL: {
        peek_next();
        struct ident *id = ident_lookup(t->data);
        if (id && id->kind == IDENT_ENUM_CONST)
            return ast_int_init(id->value, t->line_no, t->col_no);
        if (id && id->kind == IDENT_TYPEDEF)
            weak_compile_error(t->line_no, t->col_no, "Unexpected type name `%s`", t->data);
        return ast_sym_init(strdup(t->data), t->line_no, t->col_no);
    }
    case TOK_INT_LITERAL:
        peek_next();
        return parse_int_literal(t);
    case TOK_FLOAT_LITERAL:
        peek_next();
        return ast_float_init(strtod(t->data, NULL), t->line_no, t->col_no);
    case TOK_CHAR_LITERAL:
        return parse_char_literal();
    case TOK_STRING_LITERAL:
        return parse_string_literal();
    case TOK_TRUE:
    case TOK_FALSE: /* Fall through. */
        peek_next();
        return ast_bool_init(t->type == TOK_TRUE, t->line_no, t->col_no);
    case TOK_OPEN_PAREN: {
        peek_next();
        struct ast_node *expr = parse_expr();
        require_char(')');
        return expr;
    }
    case TOK_GENERIC:
        unsupported(t, "Generic selections");
    default:
        weak_compile_error(
            t->line_no,
            t->col_no,
            "Expression expected, got `%s`",
            tok_to_string(t->type)
        );
    }
}

static struct ast_node *parse_fn_call(struct ast_node *callee)
{
    if (callee->type != AST_SYMBOL)
        unsupported(peek_current(), "Calls of expressions other than function names");

    struct ast_sym *sym  = callee->ast;
    ast_array_t     args = {0};

    require_char('(');

    while (!is_char(')')) {
        vector_push_back(args, parse_assignment());
        if (!accept(TOK_COMMA))
            break;
    }

    require_char(')');

    /* __builtin_expect(x, c) is x. */
    if (!strcmp(sym->value, "__builtin_expect") && args.count == 2) {
        struct ast_node *value = vector_at(args, 0);
        ast_node_cleanup(vector_at(args, 1));
        vector_free(args);
        ast_node_cleanup(callee);
        return value;
    }

    /* Program is terminated abnormally. */
    if (!strcmp(sym->value, "__builtin_trap") || !strcmp(sym->value, "__builtin_unreachable")) {
        weak_free(sym->value);
        sym->value = strdup("abort");
        need_abort = 1;
    }

    struct ast_node *call = ast_fn_call_init(
        strdup(sym->value),
        ast_compound_init(args.count, args.data, callee->line_no, callee->col_no),
        callee->line_no,
        callee->col_no
    );

    ast_node_cleanup(callee);
    return call;
}

static struct ast_node *parse_array_access(struct ast_node *array)
{
    struct token *t = require_char('[');
    struct ast_node *idx = parse_expr();
    require_char(']');

    /* a[1][2] is single access with list of indices. */
    if (array->type == AST_ARRAY_ACCESS) {
        struct ast_array_access *access  = array->ast;
        struct ast_compound     *indices = access->indices->ast;

        indices->stmts = weak_realloc(indices->stmts, (indices->size + 1) * sizeof (struct ast_node *));
        indices->stmts[indices->size++] = idx;
        return array;
    }

    if (array->type != AST_SYMBOL)
        unsupported(t, "Subscripts of expressions other than array names");

    struct ast_sym   *sym     = array->ast;
    struct ast_node **indices = weak_calloc(1, sizeof (struct ast_node *));
    indices[0] = idx;

    struct ast_node *access = ast_array_access_init(
        strdup(sym->value),
        ast_compound_init(1, indices, array->line_no, array->col_no),
        array->line_no,
        array->col_no
    );

    ast_node_cleanup(array);
    return access;
}

/* Member access `a.b.c` is represented as
   member(a, member(b, c)). */
static struct ast_node *append_member(struct ast_node *chain, struct token *field)
{
    struct ast_member *m = chain->ast;

    while (m->member->type == AST_MEMBER)
        m = m->member->ast;

    struct ast_node *leaf = m->member;

    m->member = ast_member_init(
        leaf,
        ast_sym_init(strdup(field->data), field->line_no, field->col_no),
        leaf->line_no,
        leaf->col_no
    );

    return chain;
}

static struct ast_node *parse_postfix()
{
    struct ast_node *expr      = parse_primary();
    bool             in_member = 0;

    while (1) {
        struct token *t = peek_current();

        switch (t->type) {
        case TOK_OPEN_BOX_BRACKET:
            if (in_member)
                unsupported(t, "Subscripts of structure fields");
            expr = parse_array_access(expr);
            break;
        case TOK_OPEN_PAREN:
            expr = parse_fn_call(expr);
            in_member = 0;
            break;
        case TOK_DOT: {
            peek_next();
            struct token *field = require_token(TOK_SYMBOL);
            if (in_member) {
                expr = append_member(expr, field);
            } else {
                expr = ast_member_init(
                    expr,
                    ast_sym_init(strdup(field->data), field->line_no, field->col_no),
                    expr->line_no,
                    expr->col_no
                );
            }
            in_member = 1;
            break;
        }
        case TOK_ARROW: {
            /* p->x is (*p).x */
            peek_next();
            struct token    *field = require_token(TOK_SYMBOL);
            struct ast_node *deref = ast_unary_init(AST_PREFIX_UNARY, TOK_STAR, expr, t->line_no, t->col_no);
            expr = ast_member_init(
                deref,
                ast_sym_init(strdup(field->data), field->line_no, field->col_no),
                expr->line_no,
                expr->col_no
            );
            in_member = 1;
            break;
        }
        case TOK_INC:
        case TOK_DEC: /* Fall through. */
            peek_next();
            expr = ast_unary_init(AST_POSTFIX_UNARY, t->type, expr, t->line_no, t->col_no);
            in_member = 0;
            break;
        default:
            return expr;
        }
    }
}

static struct ast_node *parse_unary()
{
    struct token *t = peek_current();

    switch (t->type) {
    case TOK_INC:
    case TOK_DEC: /* Fall through. */
        peek_next();
        return ast_unary_init(AST_PREFIX_UNARY, t->type, parse_unary(), t->line_no, t->col_no);
    case TOK_BIT_AND: /* Address operator `&`. */
    case TOK_STAR: /* Dereference operator `*`. */
    case TOK_NOT:
    case TOK_TILDE: /* Fall through. */
        peek_next();
        return ast_unary_init(AST_PREFIX_UNARY, t->type, parse_cast(), t->line_no, t->col_no);
    case TOK_PLUS:
        peek_next();
        return parse_cast();
    case TOK_MINUS: {
        peek_next();
        struct ast_node *operand = parse_cast();

        /* Negative literal. */
        if (operand->type == AST_INT) {
            struct ast_int *i = operand->ast;
            /* Value of `int` literal is not more than INT32_MAX. */
            i->value = -i->value;
            operand->line_no = t->line_no;
            operand->col_no  = t->col_no;
            return operand;
        }
        if (operand->type == AST_FLOAT) {
            struct ast_float *f = operand->ast;
            f->value = -f->value;
            operand->line_no = t->line_no;
            operand->col_no  = t->col_no;
            return operand;
        }

        return ast_unary_init(AST_PREFIX_UNARY, TOK_MINUS, operand, t->line_no, t->col_no);
    }
    case TOK_SIZEOF:
    case TOK_ALIGNOF: /* Fall through. */
        return parse_sizeof();
    case TOK_EXTENSION:
        peek_next();
        return parse_cast();
    default:
        return parse_postfix();
    }
}

static struct ast_node *parse_cast()
{
    struct token *t = peek_current();

    if (!tok_is(t, '(') || !is_decl_start(peek_ahead(1)))
        return parse_unary();

    struct type type = {0};

    require_char('(');
    parse_type_name(&type);
    require_char(')');

    if (is_char('{'))
        unsupported(t, "Compound literals");

    struct ast_node *cast = make_cast(&type, parse_cast(), t);
    type_free(&type);
    return cast;
}

/* Binary operators of the same precedence, left associative. */
#define BINARY_LEVEL(fn, next, ...)                                     \
static struct ast_node *fn()                                            \
{                                                                       \
    static const enum token_type ops[] = { __VA_ARGS__ };               \
    struct ast_node *expr = next();                                     \
                                                                        \
    while (1) {                                                         \
        struct token *t = peek_current();                               \
        bool          found = 0;                                        \
        for (uint64_t i = 0; i < sizeof (ops) / sizeof (*ops); ++i)     \
            found |= t->type == ops[i];                                 \
        if (!found)                                                     \
            return expr;                                                \
        peek_next();                                                    \
        expr = ast_binary_init(t->type, expr, next(), t->line_no, t->col_no); \
    }                                                                   \
}

BINARY_LEVEL(parse_multiplicative, parse_cast,           TOK_STAR, TOK_SLASH, TOK_MOD)
BINARY_LEVEL(parse_additive,       parse_multiplicative, TOK_PLUS, TOK_MINUS)
BINARY_LEVEL(parse_shift,          parse_additive,       TOK_SHL, TOK_SHR)
BINARY_LEVEL(parse_relational,     parse_shift,          TOK_GT, TOK_LT, TOK_GE, TOK_LE)
BINARY_LEVEL(parse_equality,       parse_relational,     TOK_EQ, TOK_NEQ)
BINARY_LEVEL(parse_and,            parse_equality,       TOK_BIT_AND)
BINARY_LEVEL(parse_exclusive_or,   parse_and,            TOK_XOR)
BINARY_LEVEL(parse_inclusive_or,   parse_exclusive_or,   TOK_BIT_OR)
BINARY_LEVEL(parse_logical_and,    parse_inclusive_or,   TOK_AND)
BINARY_LEVEL(parse_logical_or,     parse_logical_and,    TOK_OR)

#undef BINARY_LEVEL

static struct ast_node *parse_conditional()
{
    struct ast_node *cond = parse_logical_or();
    struct token    *t    = peek_current();

    if (!accept(TOK_QUESTION_MARK))
        return cond;

    struct ast_node *lhs = parse_expr();
    require_char(':');
    struct ast_node *rhs = parse_conditional();

    return ast_conditional_init(cond, lhs, rhs, t->line_no, t->col_no);
}

static bool is_assign_op(enum token_type t)
{
    switch (t) {
    case TOK_ASSIGN:
    case TOK_MUL_ASSIGN:
    case TOK_DIV_ASSIGN:
    case TOK_MOD_ASSIGN:
    case TOK_PLUS_ASSIGN:
    case TOK_MINUS_ASSIGN:
    case TOK_SHL_ASSIGN:
    case TOK_SHR_ASSIGN:
    case TOK_BIT_AND_ASSIGN:
    case TOK_BIT_OR_ASSIGN:
    case TOK_XOR_ASSIGN:
        return 1;
    default:
        return 0;
    }
}

/* Assignment is right associative. */
static struct ast_node *parse_assignment()
{
    struct ast_node *expr = parse_conditional();
    struct token    *t    = peek_current();

    if (!is_assign_op(t->type))
        return expr;

    peek_next();
    return ast_binary_init(t->type, expr, parse_assignment(), t->line_no, t->col_no);
}



/**********************************************
 **              Statements                  **
 **********************************************/
static struct ast_node *make_compound(ast_array_t *stmts, struct token *loc)
{
    return ast_compound_init(stmts->count, stmts->data, loc->line_no, loc->col_no);
}

static struct ast_node *parse_compound()
{
    ast_array_t   stmts = {0};
    struct token *start = require_char('{');

    scope_start();
    while (!is_char('}')) {
        if (is(TOK_EOF))
            require_char('}');
        parse_stmt(&stmts);
    }
    scope_end();

    require_char('}');

    return make_compound(&stmts, start);
}

/* Body of selection and iteration statements is
   always represented as compound statement. */
static struct ast_node *parse_body()
{
    struct token *start = peek_current();

    if (tok_is(start, '{'))
        return parse_compound();

    if (is_decl_start(start))
        weak_compile_error(start->line_no, start->col_no, "Declaration is not a statement");

    ast_array_t stmts = {0};

    /* Selection and iteration statement is a block
       itself (C11, 6.8.4.3, 6.8.5.5). */
    scope_start();
    parse_stmt(&stmts);
    scope_end();

    return make_compound(&stmts, start);
}

static struct ast_node *parse_if()
{
    struct token    *start     = require_token(TOK_IF);
    struct ast_node *cond      = NULL;
    struct ast_node *then_body = NULL;
    struct ast_node *else_body = NULL;

    require_char('(');
    cond = parse_expr();
    require_char(')');

    then_body = parse_body();

    if (accept(TOK_ELSE))
        else_body = parse_body();

    return ast_if_init(cond, then_body, else_body, start->line_no, start->col_no);
}

struct case_label {
    struct token    *start;
    struct ast_node *value;
    ast_array_t      body;
};

static void finish_case(ast_array_t *cases, struct case_label *label)
{
    if (!label->start)
        return;

    vector_push_back(*cases, ast_case_init(
        label->value,
        make_compound(&label->body, label->start),
        label->start->line_no,
        label->start->col_no
    ));

    memset(label, 0, sizeof (*label));
}

/* Labels are allowed only at the top level of switch body. */
static struct ast_node *parse_switch()
{
    struct token     *start    = require_token(TOK_SWITCH);
    ast_array_t       cases    = {0};
    struct case_label label    = {0};
    bool              has_dflt = 0;
    vector_t(int32_t) values   = {0};

    require_char('(');
    struct ast_node *cond = parse_expr();
    require_char(')');

    if (!is_char('{'))
        unsupported(peek_current(), "Switch statements without compound body");

    struct token *body_start = require_char('{');

    ++switch_depth;
    scope_start();

    while (!is_char('}')) {
        struct token *t = peek_current();

        if (t->type == TOK_CASE) {
            peek_next();
            finish_case(&cases, &label);

            struct token *v_tok = peek_current();
            int32_t       v     = parse_const_expr();

            vector_foreach(values, i)
                if (vector_at(values, i) == v)
                    weak_compile_error(t->line_no, t->col_no, "Duplicate case value %d", v);
            vector_push_back(values, v);

            require_char(':');
            label.start = t;
            label.value = ast_int_init(v, v_tok->line_no, v_tok->col_no);
            continue;
        }

        if (t->type == TOK_DEFAULT) {
            peek_next();
            if (has_dflt)
                weak_compile_error(t->line_no, t->col_no, "Multiple default labels in one switch");
            has_dflt = 1;
            finish_case(&cases, &label);
            require_char(':');
            label.start = t;
            continue;
        }

        if (t->type == TOK_EOF)
            require_char('}');

        if (!label.start)
            unsupported(t, "Statements before the first case label");

        parse_stmt(&label.body);
    }

    finish_case(&cases, &label);

    scope_end();
    --switch_depth;

    require_char('}');
    vector_free(values);

    return ast_switch_init(
        cond,
        make_compound(&cases, body_start),
        start->line_no,
        start->col_no
    );
}

static struct ast_node *parse_loop_body()
{
    ++loops_depth;
    struct ast_node *body = parse_body();
    --loops_depth;
    return body;
}

static struct ast_node *parse_while()
{
    struct token *start = require_token(TOK_WHILE);

    require_char('(');
    struct ast_node *cond = parse_expr();
    require_char(')');

    struct ast_node *body = parse_loop_body();

    return ast_while_init(cond, body, start->line_no, start->col_no);
}

static struct ast_node *parse_do_while()
{
    struct token *start = require_token(TOK_DO);

    struct ast_node *body = parse_loop_body();

    require_token(TOK_WHILE);
    require_char('(');
    struct ast_node *cond = parse_expr();
    require_char(')');
    require_char(';');

    return ast_do_while_init(body, cond, start->line_no, start->col_no);
}

/* Expressions of for header, `i++, j++` become compound. */
static struct ast_node *expr_list_to_node(ast_array_t *list)
{
    if (list->count == 1) {
        struct ast_node *node = vector_at(*list, 0);
        vector_free(*list);
        return node;
    }

    struct ast_node *first = vector_at(*list, 0);
    return ast_compound_init(list->count, list->data, first->line_no, first->col_no);
}

/* for (decl : expr) { ... }
        ^
        Starting from here. */
static bool try_parse_for_range(struct token *start, struct ast_node **out)
{
    struct token      *rollback = tok_begin;
    struct decl_spec   spec     = {0};
    struct declarator  d        = {0};

    parse_decl_spec(&spec);
    if (spec.struct_decl || (!is_char('*') && !is(TOK_SYMBOL))) {
        decl_spec_free(&spec);
        tok_begin = rollback;
        return 0;
    }

    parse_declarator(&d, /*abstract=*/0);

    if (!is_char(':') || d.is_fn) {
        decl_spec_free(&spec);
        tok_begin = rollback;
        return 0;
    }

    struct type t = {0};
    type_of(&t, &spec, &d);
    require_char(':');

    struct ast_node *iter = make_decl(&t, d.name, NULL, d.dims_loc, spec.line_no, spec.col_no);
    ident_put_typed(d.name->data, IDENT_OBJECT, &t);
    type_free(&t);
    decl_spec_free(&spec);

    struct ast_node *range_target = parse_expr();
    require_char(')');
    struct ast_node *body = parse_loop_body();

    *out = ast_for_range_init(iter, range_target, body, start->line_no, start->col_no);
    return 1;
}

/* for (init; cond; increment) body

   Initializer with several declarations

     for (int i = 0, j = 0; ...) { ... }

   is moved out of the loop:

     { int i = 0; int j = 0; for (; ...) { ... } } */
static struct ast_node *parse_for()
{
    struct token    *start     = require_token(TOK_FOR);
    struct ast_node *init      = NULL;
    struct ast_node *cond      = NULL;
    struct ast_node *increment = NULL;
    ast_array_t      decls     = {0};

    require_char('(');
    scope_start();

    if (is_decl_start(peek_current())) {
        struct ast_node *range = NULL;
        if (try_parse_for_range(start, &range)) {
            scope_end();
            return range;
        }

        parse_local_decl(&decls);
        if (decls.count == 1) {
            init = vector_at(decls, 0);
            vector_free(decls);
        }
    } else if (!accept(TOK_SEMICOLON)) {
        ast_array_t list = {0};
        parse_expr_list(&list);
        init = expr_list_to_node(&list);
        require_char(';');
    }

    if (!is_char(';'))
        cond = parse_expr();
    require_char(';');

    if (!is_char(')')) {
        ast_array_t list = {0};
        parse_expr_list(&list);
        increment = expr_list_to_node(&list);
    }
    require_char(')');

    struct ast_node *body = parse_loop_body();
    scope_end();

    struct ast_node *loop = ast_for_init(init, cond, increment, body, start->line_no, start->col_no);

    if (decls.count == 0)
        return loop;

    vector_push_back(decls, loop);
    return make_compound(&decls, start);
}

static struct ast_node *parse_return()
{
    struct token    *start = require_token(TOK_RETURN);
    struct ast_node *body  = NULL;

    if (!is_char(';'))
        body = parse_expr();

    require_char(';');

    return ast_ret_init(body, start->line_no, start->col_no);
}

/* Statement (C11, 6.8) or declaration inside block. May
   produce several AST statements, or no statements at all. */
static void parse_stmt(ast_array_t *out)
{
    struct token *t = peek_current();

    switch (t->type) {
    case TOK_OPEN_CURLY_BRACKET:
        vector_push_back(*out, parse_compound());
        return;
    case TOK_SEMICOLON:
        peek_next();
        return;
    case TOK_IF:
        vector_push_back(*out, parse_if());
        return;
    case TOK_SWITCH:
        vector_push_back(*out, parse_switch());
        return;
    case TOK_FOR:
        vector_push_back(*out, parse_for());
        return;
    case TOK_DO:
        vector_push_back(*out, parse_do_while());
        return;
    case TOK_WHILE:
        vector_push_back(*out, parse_while());
        return;
    case TOK_RETURN:
        vector_push_back(*out, parse_return());
        return;
    case TOK_BREAK:
        peek_next();
        if (loops_depth == 0 && switch_depth == 0)
            weak_compile_error(t->line_no, t->col_no, "Break statement not within loop or switch");
        require_char(';');
        vector_push_back(*out, ast_break_init(t->line_no, t->col_no));
        return;
    case TOK_CONTINUE:
        peek_next();
        if (loops_depth == 0)
            weak_compile_error(t->line_no, t->col_no, "Continue statement not within a loop");
        require_char(';');
        vector_push_back(*out, ast_continue_init(t->line_no, t->col_no));
        return;
    case TOK_CASE:
    case TOK_DEFAULT: /* Fall through. */
        if (switch_depth == 0)
            weak_compile_error(t->line_no, t->col_no, "`%s` label not within a switch statement", tok_to_string(t->type));
        unsupported(t, "Case labels inside nested statements");
    case TOK_GOTO:
        unsupported(t, "Goto statements");
    case TOK_ASM:
        unsupported(t, "Inline assembly statements");
    case TOK_ATTRIBUTE:
        /* __attribute__((fallthrough)); */
        if (!is_decl_start(peek_ahead(1)) || tok_is(peek_ahead(1), '(')) {
            skip_gnu_attributes();
            if (accept(TOK_SEMICOLON))
                return;
            parse_stmt(out);
            return;
        }
        break;
    case TOK_EXTENSION:
        peek_next();
        parse_stmt(out);
        return;
    case TOK_STATIC_ASSERT:
        parse_static_assert();
        return;
    default:
        break;
    }

    if (t->type == TOK_SYMBOL && tok_is(peek_ahead(1), ':'))
        unsupported(t, "Labeled statements");

    if (is_decl_start(t)) {
        parse_local_decl(out);
        return;
    }

    parse_expr_list(out);
    require_char(';');
}



/**********************************************
 **         External definitions             **
 **********************************************/
static struct ast_node *parse_fn_def(struct decl_spec *spec, struct declarator *d, struct type *ret)
{
    struct ast_compound *params = d->params->ast;

    scope_start();
    for (uint64_t i = 0; i < params->size; ++i) {
        struct ast_node *param = params->stmts[i];
        assert(param->type == AST_VAR_DECL);
        struct ast_var_decl *var = param->ast;

        if (var->name[0] == '\0')
            weak_compile_error(param->line_no, param->col_no, "Parameter name omitted");

        struct type t = { .dt = var->dt, .ptr_depth = var->ptr_depth };
        ident_put_typed(var->name, IDENT_OBJECT, &t);
    }

    struct ast_node *body = parse_compound();
    scope_end();

    return ast_fn_decl_init(
        ret->dt,
        ret->ptr_depth,
        strdup(d->name->data),
        d->params,
        body,
        spec->line_no,
        spec->col_no
    );
}

/* External declaration (C11, 6.9). */
static void parse_external_decl(ast_array_t *out)
{
    if (accept(TOK_SEMICOLON))
        return;

    if (is(TOK_STATIC_ASSERT)) {
        parse_static_assert();
        return;
    }

    struct decl_spec spec = {0};

    parse_decl_spec(&spec);

    if (spec.struct_decl) {
        vector_push_back(*out, spec.struct_decl);
        spec.struct_decl = NULL;
    }

    if (accept(TOK_SEMICOLON)) {
        decl_spec_free(&spec);
        return;
    }

    bool first = 1;

    do {
        struct declarator d = {0};
        struct type       t = {0};

        parse_declarator(&d, /*abstract=*/0);
        type_of(&t, &spec, &d);

        if (spec.is_typedef) {
            if (d.is_fn)
                unsupported(d.name, "Function typedefs");

            /* typedef struct { ... } name; */
            if (first && out->count > 0 && t.dt == D_T_STRUCT && t.type_name &&
                !strncmp(t.type_name, "__anon_struct_", 14) && vector_back(*out)->type == AST_STRUCT_DECL) {
                struct ast_struct_decl *decl = vector_back(*out)->ast;
                if (!strcmp(decl->name, t.type_name)) {
                    weak_free(decl->name);
                    decl->name = strdup(d.name->data);
                    weak_free(t.type_name);
                    t.type_name = strdup(d.name->data);
                    weak_free(spec.type.type_name);
                    spec.type.type_name = strdup(d.name->data);
                }
            }

            ident_put_typed(d.name->data, IDENT_TYPEDEF, &t);
            type_free(&t);
            first = 0;
            continue;
        }

        if (!d.is_fn) {
            if (spec.is_thread_local)
                unsupported(d.name, "Thread-local variables");

            ident_put_typed(d.name->data, IDENT_OBJECT, &t);
            vector_push_back(*out, parse_static_object(
                &spec, &d, &t,
                spec.is_static ? AST_STORAGE_STATIC
                    : spec.is_extern ? AST_STORAGE_EXTERN
                    : AST_STORAGE_GLOBAL,
                /*file_scope=*/1
            ));
            struct ident *id = ident_lookup(d.name->data);
            type_free(&id->type);
            type_copy(&id->type, &t);
            type_free(&t);
            first = 0;
            continue;
        }

        if (t.dims_count > 0)
            weak_compile_error(d.name->line_no, d.name->col_no, "Function cannot return array");

        if (spec.is_thread_local)
            weak_compile_error(d.name->line_no, d.name->col_no, "Function declared _Thread_local");

        /* Internal linkage is kept by later declarations. */
        struct ident *prev      = ident_lookup(d.name->data);
        bool          is_static = spec.is_static || (prev && prev->kind == IDENT_FUNCTION && prev->is_static);

        ident_put_typed(d.name->data, IDENT_FUNCTION, &t);
        ident_lookup(d.name->data)->is_static = is_static;

        if (first && is_char('{')) {
            struct ast_node *fn = parse_fn_def(&spec, &d, &t);
            if (is_static)
                ((struct ast_fn_decl *) fn->ast)->storage = AST_STORAGE_STATIC;
            vector_push_back(*out, fn);
            type_free(&t);
            decl_spec_free(&spec);
            return;
        }

        /* Prototype. */
        vector_push_back(*out, ast_fn_decl_init(
            t.dt,
            t.ptr_depth,
            strdup(d.name->data),
            d.params,
            /*body=*/NULL,
            spec.line_no,
            spec.col_no
        ));
        if (is_static)
            ((struct ast_fn_decl *) vector_back(*out)->ast)->storage = AST_STORAGE_STATIC;

        type_free(&t);
        first = 0;
    } while (accept(TOK_COMMA));

    require_char(';');
    decl_spec_free(&spec);
}

static void reset_state(const struct token *begin, const struct token *end)
{
    tok_begin       = (struct token *) begin;
    tok_end         = (struct token *) end;
    loops_depth     = 0;
    switch_depth    = 0;
    scope_depth     = 0;
    anon_struct_idx = 0;
    init_idx        = 0;
    file_idx        = 0;
    need_abort      = 0;

    memset(&tok_eof, 0, sizeof (tok_eof));
    tok_eof.type = TOK_EOF;
    if (end > begin) {
        tok_eof.line_no = (end - 1)->line_no;
        tok_eof.col_no  = (end - 1)->col_no;
    }

    vector_init(idents);
}

struct ast_node *parse(const struct token *begin, const struct token *end)
{
    ast_array_t global_stmts = {0};

    reset_state(begin, end);

    while (!is(TOK_EOF))
        parse_external_decl(&global_stmts);

    /* void abort(void); for __builtin_trap(). */
    if (need_abort) {
        vector_push_back(global_stmts, NULL);
        memmove(global_stmts.data + 1, global_stmts.data, (global_stmts.count - 1) * sizeof (struct ast_node *));
        vector_at(global_stmts, 0) = ast_fn_decl_init(
            D_T_VOID, 0, strdup("abort"), ast_compound_init(0, NULL, 0, 0), NULL, 0, 0
        );
    }

    /* Global scope. */
    vector_foreach(idents, i) {
        weak_free(vector_at(idents, i).name);
        type_free(&vector_at(idents, i).type);
    }
    vector_free(idents);

    return ast_compound_init(
        /*size=*/global_stmts.count,
        /*stmts=*/global_stmts.data,
        /*line_no=*/0,
        /*col_no=*/0
    );
}

/*
Однажды болезнями, стонами, страхами затаёнными
Ты придёшь на голос мой - я позову.
Тропы родными протоптаны,
Мрамор высечен, ямы закопаны.
С головой под землёй в нижнем ряду.
Горя слезами невечными,
Зеркалами завешанными
Ты пойдёшь вслед за мной - я провожу.
*/
