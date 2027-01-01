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
#include "front_end/ast/ast_type.h"
#include "front_end/lex/data_type.h"
#include "front_end/lex/lex.h"
#include "front_end/parse/parse.h"
#include "front_end/lex/tok_type.h"
#include "front_end/parse/asm.h"
#include "util/alloc.h"
#include "util/crc32.h"
#include "util/diagnostic.h"
#include "util/vector.h"
#include "util/sym_attr.h"
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef vector_t(struct ast_node *) ast_array_t;

#define parse_max_array_dims 16
/* Upper bound of stores, generated for array initializer. */
#define parse_max_init_stores 4096
/* Zeroed tail of one-dimensional array longer than this is
   initialized with a loop instead of separate stores. */
#define parse_max_init_zero_unroll 16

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
/* Lexed file itself. */
static const char   *lexed_file;
/* Declarator being parsed has __attribute__ ((unused)),
   declarations made by make_decl() are marked. */
static bool          cur_unused;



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
    if (t->file_idx == file_idx || t->type == TOK_EOF) {
        return;
    }

    const char *name = lex_file_name(t->file_idx);

    file_idx = t->file_idx;
    /* Source lines are read from file itself, since lines of
       preprocessed input don't match the original file. */
    weak_set_source_filename(name ?: lexed_file);
}

static struct token *peek_next()
{
    struct token *t = peek_current();
    track_file(t);
    if (tok_begin < tok_end) {
        ++tok_begin;
    }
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
    if (!is(t)) {
        return 0;
    }
    peek_next();
    return 1;
}

static bool accept_char(char c)
{
    if (!is_char(c)) {
        return 0;
    }
    peek_next();
    return 1;
}

static struct token *require_token(enum token_type t)
{
    struct token *curr_tok = peek_current();

    if (curr_tok->type != t) {
        weak_compile_error(
            curr_tok->line_no,
            curr_tok->col_no,
            "Expected `%s`, got `%s`",
            tok_to_string(t), tok_to_string(curr_tok->type)
        );
    }

    return peek_next();
}

static struct token *require_char(char c)
{
    return require_token(tok_char_to_tok(c));
}

noreturn static void parse_error_unsupported(struct token *t, const char *what)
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
    int32_t         dims[parse_max_array_dims];
    /** Alignment of typedef with attribute `aligned`, or 0 for
        the natural one. */
    uint32_t        align;
};

static void type_copy(struct type *to, const struct type *from)
{
    memcpy(to, from, sizeof (*to));
    to->type_name = from->type_name ? strdup(from->type_name) : NULL;
}

static void type_free(struct type *t)
{
    if (t->type_name) {
        weak_free(t->type_name);
    }
    t->type_name = NULL;
}

/* Names of types, which are freed with parser state. */
static vector_t(char *) borrowed_names;

/* Size of type as it is represented by compiler. */
static int32_t type_size(struct type *t, struct token *loc);

/* Function type is `void`, which name keeps the type returned
   by function and types of its parameters:

     fn:<data type>:<pointer depth>:<parameters>:<name of returned type>

   so pointer to function is `void *` for everything behind
   the parser. Parameters are `<data type>.<pointer depth>,`
   each, arguments of call through pointer are converted to
   them. See fn_signature(). */
#define FN_TYPE_PREFIX "fn:"

/* Pointer to array, like `T (*)[N][M]`, is pointer to `T`,
   which name keeps pointer depth of `T`, dimensions of the
   array and name of `T`:

     row:<pointer depth>:<N>,<M>:<name of T>

   so it is `T *` for everything behind the parser, while
   dereference gives the array, see type_deref(). Pointer to
   such pointer has the same name. */
#define ROW_TYPE_PREFIX "row:"

static bool type_has_row(const struct type *t)
{
    return t->dims_count == 0 && t->type_name &&
           !strncmp(t->type_name, ROW_TYPE_PREFIX, sizeof (ROW_TYPE_PREFIX) - 1);
}

/* Whether `t` points to array. */
static bool type_is_row(const struct type *t)
{
    if (!type_has_row(t)) {
        return 0;
    }
    unsigned elem_ptr = (unsigned) strtoul(t->type_name + sizeof (ROW_TYPE_PREFIX) - 1, NULL, 10);
    return t->ptr_depth == elem_ptr + 1;
}

/* Pointer to `array`. Name of type is allocated, caller owns it. */
static void row_type_make(struct type *out, const struct type *array)
{
    const char *name = array->type_name ? array->type_name : "";
    size_t      len  = strlen(name) + 16 * (array->dims_count + 1) + 8;
    char       *buf  = weak_calloc(1, len);
    size_t      at   = 0;

    at += snprintf(buf + at, len - at, ROW_TYPE_PREFIX "%u:", array->ptr_depth);
    for (uint16_t i = 0; i < array->dims_count; ++i) {
        at += snprintf(buf + at, len - at, "%s%d", i ? "," : "", array->dims[i]);
    }
    snprintf(buf + at, len - at, ":%s", name);

    memset(out, 0, sizeof (*out));
    out->dt        = array->dt;
    out->ptr_depth = array->ptr_depth + 1;
    out->type_name = buf;
}

/* Array, which row pointer `t` points to. Name of type is
   freed with parser state. */
static void row_type_deref(struct type *t)
{
    const char *at   = t->type_name + sizeof (ROW_TYPE_PREFIX) - 1;
    char       *end  = NULL;

    (void) strtoul(at, &end, 10);
    at = end + 1;
    t->dims_count = 0;
    while (1) {
        t->dims[t->dims_count++] = (int32_t) strtol(at, &end, 10);
        if (*end != ',') {
            break;
        }
        at = end + 1;
    }
    --t->ptr_depth;
    t->type_name = end[1] ? strdup(end + 1) : NULL;
    if (t->type_name) {
        vector_push_back(borrowed_names, t->type_name);
    }
}

/* Variable arguments (see prelude in compiler/compiler.c):
   va_list type and helper functions. */
#define VA_LIST_TYPEDEF "__fcc_va_list"
#define VA_START_FN     "__fcc_va_start"
#define VA_ARG_FN       "__fcc_va_arg"
#define VA_ARG_FP_FN    "__fcc_va_arg_fp"
#define VA_COPY_FN      "__fcc_va_copy"
#define VA_REGS_OBJECT  "__fcc_va_regs"
#define VA_STACK_OBJECT "__fcc_va_stack"
/* alloca() of prelude. */
#define ALLOCA_FN       "__fcc_alloca"
/* Memory of variable length arrays. */
#define VLA_ALLOC_FN    "__fcc_vla_alloc"
#define VLA_FREE_FN     "__fcc_vla_free"

static bool type_is_fn(const struct type *t)
{
    return t->dt == D_T_VOID && t->type_name &&
           !strncmp(t->type_name, FN_TYPE_PREFIX, sizeof (FN_TYPE_PREFIX) - 1);
}

/* Parameters of function for name of its type. String is freed
   with parser state. */
static const char *fn_signature(const struct type *params, uint32_t count)
{
    size_t len = 32 * (size_t) count + 1;
    char  *buf = weak_calloc(1, len);
    size_t at  = 0;

    for (uint32_t i = 0; i < count; ++i) {
        at += snprintf(buf + at, len - at, "%d.%u,", params[i].dt, params[i].ptr_depth);
    }
    vector_push_back(borrowed_names, buf);
    return buf;
}

/* Type of function returning `ret`, `sig` is fn_signature() or NULL. */
static void fn_type_make(struct type *out, const struct type *ret, const char *sig)
{
    const char *ret_name = ret->type_name ? ret->type_name : "";
    size_t      len      = strlen(ret_name) + (sig ? strlen(sig) : 0) + 64;

    memset(out, 0, sizeof (*out));
    out->dt        = D_T_VOID;
    out->type_name = weak_calloc(1, len);
    snprintf(out->type_name, len, FN_TYPE_PREFIX "%d:%u:%s:%s",
             ret->dt, ret->ptr_depth, sig ? sig : "", ret_name);
}

/* Type returned by function of type `fn`. Name of type
   is allocated, caller frees it. */
static void fn_type_ret(const struct type *fn, struct type *ret)
{
    const char *at    = fn->type_name + sizeof (FN_TYPE_PREFIX) - 1;
    char       *end   = NULL;
    int         dt    = (int) strtol(at, &end, 10);
    unsigned    depth = (unsigned) strtoul(end + 1, &end, 10);

    memset(ret, 0, sizeof (*ret));
    ret->dt        = (enum data_type) dt;
    ret->ptr_depth = (uint16_t) depth;
    end = strchr(end + 1, ':');
    ret->type_name = end[1] ? strdup(end + 1) : NULL;
}

/* Next parameter of function type. `*at` is NULL at the start.

   \return Whether there is one. */
static bool fn_type_param(const struct type *fn, const char **at, struct type *param)
{
    char *end = NULL;

    if (!*at) {
        const char *p = fn->type_name + sizeof (FN_TYPE_PREFIX) - 1;
        p = strchr(p, ':') + 1;
        *at = strchr(p, ':') + 1;
    }
    if (**at == ':') {
        return 0;
    }

    memset(param, 0, sizeof (*param));
    param->dt        = (enum data_type) strtol(*at, &end, 10);
    param->ptr_depth = (uint16_t) strtoul(end + 1, &end, 10);
    *at = end + 1;
    return 1;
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
    /** Function declared with __attribute__ ((unused)). */
    bool             is_unused;
    /** Function returns structure through hidden pointer. */
    bool             sret;
    /** Types of parameters of function (or of function type,
        `typedef int fn(int);`), if known. */
    struct type     *params;
    uint32_t         params_count;
    /** Function type, which parameter list ends with `...`. */
    bool             is_variadic;
    struct type      type;  /** Of typedef or object. */
    int32_t          value; /** Of enumeration constant. */
    uint32_t         depth;
    /** Function is called by this name, `f() __asm__ ("name")`. */
    char            *asm_name;
    /** Object is variable length array: number of variable
        `__vlaN`, which keeps its size in bytes, or 0. */
    uint32_t         vla_idx;
    /** Earlier identifier with the same hash of name: its index
        in `idents` + 1, or 0. */
    uint64_t         chain;
};

static vector_t(struct ident) idents;
/* Hash of name -> index of the last such identifier + 1. Headers
   declare thousands of names, each symbol token is looked up. */
#define IDENT_BUCKETS 16384
static uint64_t               ident_buckets[IDENT_BUCKETS];
static uint32_t               scope_depth;

struct tag;
static struct tag *tag_lookup(const char *name);
static void type_layout(struct type *t, struct token *loc, uint64_t *size, uint64_t *align);

static int32_t type_size(struct type *t, struct token *loc)
{
    uint64_t size  = 0;
    uint64_t align = 0;
    type_layout(t, loc, &size, &align);
    return (int32_t) size;
}

static uint64_t *ident_bucket(const char *name)
{
    /* FNV-1a. */
    uint32_t h = 2166136261U;
    for (; *name; ++name) {
        h = (h ^ (uint8_t) *name) * 16777619U;
    }
    return &ident_buckets[(h ^ (h >> 16)) % IDENT_BUCKETS];
}

static void scope_start()
{
    ++scope_depth;
}

static void scope_end()
{
    while (idents.count > 0 && vector_back(idents).depth == scope_depth) {
        struct ident *id = &vector_back(idents);
        *ident_bucket(id->name) = id->chain;
        weak_free(id->name);
        if (id->asm_name) {
            weak_free(id->asm_name);
        }
        type_free(&id->type);
        for (uint32_t i = 0; i < id->params_count; ++i) {
            type_free(&id->params[i]);
        }
        weak_free(id->params);
        vector_pop_back(idents);
    }
    --scope_depth;
}

static struct ident *ident_lookup(const char *name)
{
    for (uint64_t i = *ident_bucket(name); i > 0; i = vector_at(idents, i - 1).chain) {
        struct ident *id = &vector_at(idents, i - 1);
        if (!strcmp(id->name, name)) {
            return id;
        }
    }
    return NULL;
}

/* Function called by its symbol name, `f() __asm__ ("name")`. */
static struct ident *ident_lookup_fn(const char *name)
{
    struct ident *id = ident_lookup(name);

    if (id) {
        return id;
    }
    vector_foreach_back(idents, i) {
        id = &vector_at(idents, i);
        if (id->kind == IDENT_FUNCTION && id->asm_name && !strcmp(id->asm_name, name)) {
            return id;
        }
    }
    return NULL;
}

static struct ident *ident_put(const char *name, enum ident_kind kind)
{
    uint64_t    *bucket = ident_bucket(name);
    struct ident id     = {
        .name  = strdup(name),
        .kind  = kind,
        .depth = scope_depth,
        .chain = *bucket
    };
    vector_push_back(idents, id);
    *bucket = idents.count;
    return &vector_back(idents);
}

static void ident_put_typed(const char *name, enum ident_kind kind, struct type *t)
{
    struct ident *id = ident_put(name, kind);
    type_copy(&id->type, t);
}

static bool is_typedef_name(struct token *t)
{
    if (t->type != TOK_SYMBOL) {
        return 0;
    }

    struct ident *id = ident_lookup(t->data);
    return id && id->kind == IDENT_TYPEDEF;
}



/**********************************************
 **         Structures and unions            **
 **********************************************/
struct member {
    char        *name;
    struct type  type;
    uint64_t     offset;
};

/* Anonymous structure or union member: range of members of
   enclosing one, which braced initializer may cover. */
struct anon_group {
    uint64_t    first;
    uint64_t    count;
    uint64_t    offset;
    const char *tag;
};

/* Layout of structure or union (C11, 6.7.2.1). */
struct tag {
    char                   *name;
    bool                    is_union;
    bool                    complete;
    /* Limit of alignment of members, 0 if there is none. */
    uint64_t                pack;
    uint64_t                size;
    uint64_t                align;
    /* End of the last member in bits, bit-fields share bytes. */
    uint64_t                bits;
    vector_t(struct member) members;
    vector_t(struct anon_group) anons;
};

/* Bit-field member has type of its storage unit, which name
   keeps width and bit offset of the field in the unit:

     bits:<width>:<offset>

   so it is the unit for copies and initializers, while member
   access extracts the field, see bitfield_read(). */
#define BITS_TYPE_PREFIX "bits:"

static bool type_bitfield(const struct type *t, uint32_t *width, uint32_t *off)
{
    if (t->ptr_depth > 0 || t->dims_count > 0 || !t->type_name ||
        strncmp(t->type_name, BITS_TYPE_PREFIX, sizeof (BITS_TYPE_PREFIX) - 1)) {
        return 0;
    }

    char *end = NULL;
    *width = (uint32_t) strtoul(t->type_name + sizeof (BITS_TYPE_PREFIX) - 1, &end, 10);
    *off   = (uint32_t) strtoul(end + 1, NULL, 10);
    return 1;
}

static vector_t(struct tag *) tags;
/* Names, which are freed after parsing, see cast_to_type(). */
/* Function, which body is parsed: name for __func__, and
   for va_start() number of named arguments passed in
   integer registers. */
static const char            *cur_fn_name;
/* Members of structure are parsed. */
static uint32_t               struct_body_depth;
/* wchar_t is unsigned short (-fshort-wchar). */
static bool                   short_wchar;
/* Operand of sizeof is not computed. */
static bool                   in_sizeof;
/* Array value inside operand of sizeof is pointer to its
   first element, but its size is size of the array. */
static struct ast_node       *sizeof_array_node;
static struct type            sizeof_array_type;
/* Values of arrays, which are pointers to their first elements,
   with types of arrays: `&array` is address of the array. */
struct array_value {
    struct ast_node *node;
    struct type      type;
};
static vector_t(struct array_value) array_values;
/* Labels and `goto` statements of current function. */
static vector_t(struct token *) fn_labels;
static vector_t(struct token *) fn_gotos;
static struct type            cur_fn_ret;
static uint32_t               cur_fn_gp_params;
static uint32_t               cur_fn_fp_params;
static bool                   cur_fn_variadic;

static struct tag *tag_lookup(const char *name)
{
    vector_foreach_back(tags, i) {
        if (!strcmp(vector_at(tags, i)->name, name)) {
            return vector_at(tags, i);
        }
    }
    return NULL;
}

/* Tag, which is referenced or defined. Definition replaces
   members of tag of the same name. */
static struct tag *tag_declare(const char *name, bool is_union)
{
    struct tag *tag = tag_lookup(name);

    if (tag) {
        return tag;
    }

    tag = weak_calloc(1, sizeof (struct tag));
    tag->name = strdup(name);
    tag->is_union = is_union;
    vector_push_back(tags, tag);
    return tag;
}

static void tag_reset_members(struct tag *tag)
{
    vector_foreach(tag->members, i) {
        weak_free(vector_at(tag->members, i).name);
        type_free(&vector_at(tag->members, i).type);
    }
    vector_free(tag->members);
    vector_free(tag->anons);
}

static void tags_free()
{
    vector_foreach(tags, i) {
        struct tag *tag = vector_at(tags, i);
        tag_reset_members(tag);
        weak_free(tag->name);
        weak_free(tag);
    }
    vector_free(tags);
}

static struct member *tag_member(struct tag *tag, const char *name)
{
    vector_foreach(tag->members, i) {
        if (!strcmp(vector_at(tag->members, i).name, name)) {
            return &vector_at(tag->members, i);
        }
    }
    return NULL;
}

/* Size and alignment of object of given type. */
static void type_layout(struct type *t, struct token *loc, uint64_t *size, uint64_t *align)
{
    if (t->ptr_depth > 0) {
        *size = 8;
        *align = 8;
    } else if (t->dt == D_T_STRUCT) {
        struct tag *tag = t->type_name ? tag_lookup(t->type_name) : NULL;
        if (!tag || !tag->complete) {
            weak_compile_error(loc->line_no, loc->col_no, "Incomplete type `struct %s`",
                t->type_name ? t->type_name : "?");
        }
        *size = tag->size;
        *align = tag->align;
    } else if (t->dt == D_T_VOID || t->dt == D_T_UNKNOWN || data_type_size[t->dt] <= 0) {
        weak_compile_error(loc->line_no, loc->col_no, "Size of incomplete type `%s` requested",
            data_type_to_string(t->dt));
    } else {
        *size = data_type_size[t->dt];
        *align = *size;
    }

    if (t->align > 0) {
        *align = t->align;
    }

    for (uint16_t i = 0; i < t->dims_count; ++i) {
        if (t->dims[i] < 0) {
            weak_compile_error(loc->line_no, loc->col_no, "Size of array of unknown size requested");
        }
        *size *= t->dims[i];
    }
}

/* GNU vector, `T __attribute__ ((vector_size (N)))`, is structure
   with one unnamed member `T [N / sizeof (T)]`, so it is copied,
   passed and initialized as structure. Its name is

     vec:<data type>:<N>

   and unlike structure it can be subscripted, see make_subscript(),
   and converted to other vector, see make_cast(). */
#define VECTOR_TYPE_PREFIX "vec:"

static bool type_is_vector(const struct type *t)
{
    return t->dt == D_T_STRUCT && t->ptr_depth == 0 && t->dims_count == 0 && t->type_name &&
           !strncmp(t->type_name, VECTOR_TYPE_PREFIX, sizeof (VECTOR_TYPE_PREFIX) - 1);
}

/* Elements of vector, `T [N / sizeof (T)]`. */
static const struct type *vector_elements(const struct type *t)
{
    return &vector_at(tag_lookup(t->type_name)->members, 0).type;
}

/* Arithmetic type `t` becomes vector of `size` bytes. */
static void vector_type_make(struct type *t, uint64_t size, struct token *loc)
{
    if (t->ptr_depth > 0 || !(data_type_is_integral(t->dt) || data_type_is_float(t->dt))) {
        weak_compile_error(loc->line_no, loc->col_no, "Invalid type of vector element");
    }

    uint64_t elem = (uint64_t) data_type_size[t->dt];
    if (size == 0 || size % elem || (size & (size - 1))) {
        weak_compile_error(loc->line_no, loc->col_no, "Invalid size of vector");
    }

    char name[64];
    snprintf(name, sizeof (name), VECTOR_TYPE_PREFIX "%d:%llu", t->dt, (unsigned long long) size);

    struct tag *tag = tag_declare(name, /*is_union=*/0);
    if (!tag->complete) {
        struct member m = {
            .name = strdup(""),
            .type = { .dt = t->dt, .dims_count = 1 }
        };
        m.type.dims[0] = (int32_t) (size / elem);
        vector_push_back(tag->members, m);
        tag->size     = size;
        tag->align    = size;
        tag->bits     = size * 8;
        tag->complete = 1;
    }

    type_free(t);
    t->dt        = D_T_STRUCT;
    t->type_name = strdup(name);
    t->align     = 0;
}

/* Alignment of member limited by `#pragma pack` or attribute
   `packed`. */
static uint64_t tag_align(struct tag *tag, uint64_t align)
{
    return tag->pack && align > tag->pack ? tag->pack : align;
}

static uint64_t align_up(uint64_t value, uint64_t align)
{
    return (value + align - 1) / align * align;
}

/* Member of structure is placed after the previous one, all
   members of union are at the start. */
static uint64_t tag_add_member(
    struct tag   *tag,
    const char   *name,
    struct type  *t,
    /* Member itself is `packed` or `aligned`. */
    bool          is_packed,
    uint64_t      aligned,
    struct token *loc
) {
    uint64_t size  = 0;
    uint64_t align = 1;

    type_layout(t, loc, &size, &align);
    align = is_packed ? 1 : tag_align(tag, align);
    align = aligned > align ? aligned : align;

    uint64_t offset = tag->is_union ? 0 : align_up(tag->size, align);
    struct member m = { .name = strdup(name), .offset = offset };
    type_copy(&m.type, t);
    vector_push_back(tag->members, m);

    tag->size = offset + size > tag->size ? offset + size : tag->size;
    tag->align = align > tag->align ? align : tag->align;
    tag->bits = tag->size * 8;
    return offset;
}

/* Bit-field (C11, 6.7.2.1.11) is placed into unit of its type
   (System V ABI): at the next free bit, unless it crosses the
   boundary of unit, then at the start of the next unit. Field
   of width 0 starts the next unit. Unnamed field (NULL name)
   only takes bits. */
static void tag_add_bitfield(struct tag *tag, const char *name, struct type *t, uint32_t width, struct token *loc)
{
    uint64_t size  = 0;
    uint64_t align = 1;

    type_layout(t, loc, &size, &align);
    align = tag_align(tag, align);

    uint64_t unit = size * 8;
    uint64_t pos  = tag->is_union ? 0 : tag->bits;

    if (width > unit) {
        weak_compile_error(loc->line_no, loc->col_no, "Width of bit-field exceeds width of its type");
    }
    if (width == 0 && name) {
        weak_compile_error(loc->line_no, loc->col_no, "Named bit-field has zero width");
    }

    if (width == 0) {
        pos = align_up(pos, unit);
    } else if (pos / unit != (pos + width - 1) / unit) {
        pos = align_up(pos, unit);
    }

    if (!tag->is_union) {
        tag->bits = pos + width;
    }

    uint64_t end = (pos + width + 7) / 8;
    tag->size = end > tag->size ? end : tag->size;

    if (!name) {
        return;
    }

    char        bits[64];
    struct type ft = *t;

    snprintf(bits, sizeof (bits), BITS_TYPE_PREFIX "%u:%u", width, (unsigned) (pos % unit));
    ft.type_name = bits;

    struct member m = { .name = strdup(name), .offset = pos / unit * size };
    type_copy(&m.type, &ft);
    vector_push_back(tag->members, m);

    tag->align = align > tag->align ? align : tag->align;
}

/* Members of anonymous structure or union member are members
   of enclosing one (C11, 6.7.2.1.13). */
static void tag_add_anonymous(struct tag *tag, struct tag *anon, struct token *loc)
{
    uint64_t align  = tag_align(tag, anon->align);
    uint64_t offset = tag->is_union ? 0 : align_up(tag->size, align);

    struct anon_group g = {
        .first  = tag->members.count,
        .count  = anon->members.count,
        .offset = offset,
        .tag    = anon->name
    };
    vector_push_back(tag->anons, g);

    vector_foreach(anon->members, i) {
        struct member *am = &vector_at(anon->members, i);
        struct member  m  = { .name = strdup(am->name), .offset = offset + am->offset };
        if (tag_member(tag, am->name)) {
            weak_compile_error(loc->line_no, loc->col_no, "Duplicate member `%s`", am->name);
        }
        type_copy(&m.type, &am->type);
        vector_push_back(tag->members, m);
    }

    tag->size = offset + anon->size > tag->size ? offset + anon->size : tag->size;
    tag->align = align > tag->align ? align : tag->align;
    tag->bits = tag->size * 8;
}



/**********************************************
 **              Literals                    **
 **********************************************/
static int hex_digit(char c)
{
    if (c >= '0' && c <= '9') { return c - '0';      }
    if (c >= 'a' && c <= 'f') { return c - 'a' + 10; }
    if (c >= 'A' && c <= 'F') { return c - 'A' + 10; }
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
        case 'e':
        case 'E':  out[len++] = 27;   ++in; break; /* GNU. */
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
            if (digits == 0) {
                weak_compile_error(t->line_no, t->col_no, "\\x used with no following hex digits");
            }
            out[len++] = (char) value;
            break;
        }
        default:
            if (*in >= '0' && *in <= '7') {
                int value = 0;
                for (int i = 0; i < 3 && *in >= '0' && *in <= '7'; ++i) {
                    value = value * 8 + (*in++ - '0');
                }
                out[len++] = (char) value;
                break;
            }
            /* The character itself, as GCC does. */
            weak_compile_warn(
                t->line_no, t->col_no,
                "Unknown escape sequence `\\%c`", *in
            );
            if (*in) {
                out[len++] = *in++;
            }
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
    /* Binary literal 0b101 (GNU, C23). */
    bool binary = t->data[0] == '0' && (t->data[1] == 'b' || t->data[1] == 'B');
    uint64_t value = binary ? strtoull(t->data + 2, &end, 2) : strtoull(t->data, &end, 0);

    /* Only suffix is allowed after number, which is checked by lexer. */
    if (end == t->data || (*end != '\0' && strchr("uUlL", *end) == NULL)) {
        weak_compile_error(t->line_no, t->col_no, "Invalid integer literal `%s`", t->data);
    }

    if (errno == ERANGE) {
        weak_compile_error(t->line_no, t->col_no, "Integer literal `%s` is too large", t->data);
    }

    bool           is_unsigned = strchr(end, 'u') || strchr(end, 'U');
    bool           is_long     = strchr(end, 'l') || strchr(end, 'L');
    bool           decimal     = t->data[0] != '0' || t->data[1] == '\0';
    enum data_type dt          = D_T_ULONG;

    if (!is_unsigned && !is_long && value <= INT32_MAX) {
        dt = D_T_INT;
    } else if (is_unsigned && !is_long && value <= UINT32_MAX) {
        dt = D_T_UINT;
    } else if (!is_unsigned && !decimal && !is_long && value <= UINT32_MAX) {
        dt = D_T_UINT;
    } else if (!is_unsigned && value <= INT64_MAX) {
        dt = D_T_LONG;
    } else if (is_unsigned && value <= UINT64_MAX) {
        dt = D_T_ULONG;
    }

    struct ast_node *num = ast_int_init((int64_t) value, t->line_no, t->col_no);

    if (dt == D_T_INT) {
        return num;
    }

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

static struct ast_node *cast_to_type(struct ast_node *e, struct type *t, struct token *loc);

/* Size of character of wide literal by its prefix: u, U or L. */
static int wide_size(struct token *t)
{
    return t->data[0] == 'u' || (t->data[0] == 'L' && short_wchar) ? 2 : 4;
}

static enum data_type wide_type(struct token *t)
{
    return wide_size(t) == 2 ? D_T_USHORT : t->data[0] == 'U' ? D_T_UINT : D_T_INT;
}

/* Decode wide literal with prefix to characters. UTF-8 of source
   is converted to UTF-16 or UTF-32, escape sequences are values
   of characters. */
static uint64_t unescape_wide(struct token *t, uint64_t *out)
{
    int      size = wide_size(t);
    char    *in   = t->data + 1;
    uint64_t len  = 0;

    while (*in) {
        unsigned char c = *in;

        if (c == '\\' && in[1] == 'x') {
            uint64_t v = 0;
            for (in += 2; hex_digit(*in) >= 0; ++in) {
                v = v * 16 + hex_digit(*in);
            }
            out[len++] = size == 2 ? (uint16_t) v : (uint32_t) v;
        } else if (c == '\\') {
            /* One escape sequence, octal is up to 3 digits. */
            char         seq[5] = { in[0], in[1] };
            char         buf[5] = {0};
            int          n      = 2;
            struct token one    = *t;

            while (in[1] >= '0' && in[1] <= '7' && n < 4 && in[n] >= '0' && in[n] <= '7') {
                seq[n] = in[n];
                ++n;
            }
            one.data = seq;
            (void) unescape(&one, buf);
            out[len++] = (unsigned char) buf[0];
            in += n;
        } else {
            int      more = c >= 0xF0 ? 3 : c >= 0xE0 ? 2 : c >= 0xC0 ? 1 : 0;
            uint64_t v    = more == 3 ? c & 0x07 : more == 2 ? c & 0x0F : more == 1 ? c & 0x1F : c;

            for (++in; more > 0 && *in; --more) {
                v = v << 6 | (*in++ & 0x3F);
            }
            if (size == 2 && v > 0xFFFF) {
                out[len++] = 0xD800 + ((v - 0x10000) >> 10);
                out[len++] = 0xDC00 + ((v - 0x10000) & 0x3FF);
            } else {
                out[len++] = v;
            }
        }
    }

    return len;
}

/* Characters of adjacent literals with terminating zero, the
   first one is wide. Returns count of characters. */
static uint64_t parse_wide_chars(uint64_t **out)
{
    struct token *start = peek_current();
    uint64_t     *chars = NULL;
    uint64_t      len   = 0;

    while (is(TOK_WIDE_STRING_LITERAL) || is(TOK_STRING_LITERAL)) {
        struct token *t    = peek_next();
        struct token  wide = *t;

        /* Literal without prefix takes prefix of the first one. */
        if (t->type == TOK_STRING_LITERAL) {
            wide.data = weak_calloc(strlen(t->data) + 2, 1);
            wide.data[0] = start->data[0];
            strcpy(wide.data + 1, t->data);
        } else if (wide_size(t) != wide_size(start)) {
            weak_compile_error(t->line_no, t->col_no, "Concatenation of string literals of different types");
        }

        chars = weak_realloc(chars, (len + strlen(wide.data) + 1) * sizeof (*chars));
        len += unescape_wide(&wide, chars + len);

        if (t->type == TOK_STRING_LITERAL) {
            weak_free(wide.data);
        }
    }

    chars[len++] = 0;
    *out = chars;
    return len;
}

/* Value of u"..." is pointer to unsigned short in read-only data. */
static struct ast_node *parse_wide_string_literal()
{
    struct token  *start = peek_current();
    uint64_t      *chars = NULL;
    enum data_type dt    = wide_type(start);
    uint64_t       count = parse_wide_chars(&chars);
    int            size  = data_type_size[dt];
    char          *bytes = weak_calloc(count, size);

    for (uint64_t i = 0; i < count; ++i) {
        for (int j = 0; j < size; ++j) {
            bytes[i * size + j] = (char) (chars[i] >> (8 * j));
        }
    }
    weak_free(chars);

    /* The last byte is '\0' of narrow string. */
    struct type      array = { .dt = dt, .dims_count = 1, .dims = { count } };
    struct type      ptr   = { .dt = dt, .ptr_depth = 1 };
    struct ast_node *value = cast_to_type(
        ast_string_init(count * size - 1, bytes, start->line_no, start->col_no), &ptr, start
    );

    if (in_sizeof) {
        sizeof_array_node = value;
        sizeof_array_type = array;
    }

    struct array_value a = { .node = value, .type = array };
    vector_push_back(array_values, a);
    return value;
}

static struct ast_node *parse_wide_char_literal()
{
    struct token *t     = peek_next();
    uint64_t     *chars = weak_calloc(strlen(t->data) + 1, sizeof (*chars));
    struct type   type  = { .dt = wide_type(t) };

    if (unescape_wide(t, chars) != 1) {
        parse_error_unsupported(t, "Multi-character constants");
    }

    struct ast_node *c = ast_int_init(chars[0], t->line_no, t->col_no);
    weak_free(chars);
    return cast_to_type(c, &type, t);
}

static struct ast_node *parse_char_literal()
{
    struct token *t   = peek_next();
    char         *buf = weak_calloc(strlen(t->data) + 1, 1);
    uint64_t      len = unescape(t, buf);
    char          c   = buf[0];

    weak_free(buf);

    if (len != 1) {
        parse_error_unsupported(t, "Multi-character constants");
    }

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

/* Truncate or extend value to size and signedness of integral type. */
static int64_t int_convert(int64_t value, enum data_type dt)
{
    int bits = data_type_size[dt] * 8;
    if (bits >= 64) {
        return value;
    }
    uint64_t mask = (1ULL << bits) - 1;
    uint64_t v    = (uint64_t) value & mask;
    if (!data_type_is_unsigned(dt) && (v >> (bits - 1))) {
        v |= ~mask;
    }
    return (int64_t) v;
}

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
        if (!const_eval(cast->body, &l)) {
            return 0;
        }
        if (cast->to == D_T_BOOL) {
            *out = l != 0;
            return 1;
        }
        if (!data_type_is_integral(cast->to)) {
            return 0;
        }
        *out = int_convert(l, cast->to);
        return 1;
    }
    case AST_PREFIX_UNARY: {
        struct ast_unary *unary = ast->ast;
        if (!const_eval(unary->operand, &l)) {
            return 0;
        }
        switch (unary->op) {
        case TOK_MINUS: *out = -l; return 1;
        case TOK_NOT:   *out = !l; return 1;
        case TOK_TILDE: *out = ~l; return 1;
        default:        return 0;
        }
    }
    case AST_CONDITIONAL: {
        struct ast_conditional *cond = ast->ast;
        if (!const_eval(cond->cond, &l)) {
            return 0;
        }
        return const_eval(l ? cond->lhs : cond->rhs, out);
    }
    case AST_BINARY: {
        struct ast_binary *bin = ast->ast;
        if (!const_eval(bin->lhs, &l) || !const_eval(bin->rhs, &r)) {
            return 0;
        }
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

static int64_t parse_const_expr()
{
    struct token    *start = peek_current();
    struct ast_node *expr  = parse_conditional();
    int64_t          value = 0;

    if (!const_eval(expr, &value)) {
        weak_compile_error(
            start->line_no, start->col_no,
            "Integer constant expression expected"
        );
    }

    ast_node_cleanup(expr);
    return value;
}

/* _Static_assert ( constant-expression , string-literal ) ; */
static void parse_static_assert()
{
    struct token *start = require_token(TOK_STATIC_ASSERT);

    require_char('(');
    int64_t value = parse_const_expr();
    require_char(',');
    struct ast_node *msg = parse_string_literal();
    require_char(')');
    require_char(';');

    if (!value) {
        weak_compile_error(
            start->line_no, start->col_no,
            "Static assertion failed: \"%s\"",
            ((struct ast_string *) msg->ast)->value
        );
    }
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
    bool             is_inline;
    /** GNU `__auto_type`, type is given by initializer. */
    bool             is_auto_type;
    /** Known GNU attributes applied to all declarators,
        see enum gnu_attr. */
    uint32_t         attrs;
    /** Attributes of declared symbols. */
    struct sym_attr  sym;
    /** Structure definition met in specifiers, like
        `struct s { int a; } var;`. */
    struct ast_node *struct_decl;
    /** Typedef name, which gives the type, or NULL. */
    const char      *typedef_name;
    uint32_t         line_no;
    uint32_t         col_no;
};

struct declarator {
    /** NULL for abstract declarator. */
    struct token    *name;
    /** Known GNU attributes of this declarator, see enum gnu_attr. */
    uint32_t         attrs;
    /** Attributes of declared symbol. */
    struct sym_attr  sym;
    uint16_t         ptr_depth;
    uint16_t         dims_count;
    int32_t          dims[parse_max_array_dims];
    /** Location of each dimension size expression. */
    struct token    *dims_loc[parse_max_array_dims];
    bool             is_fn;
    /** Function parameters. Compound of declarations. */
    struct ast_node *params;
    /** Types of parameters as declared. Structure passed by
        value is pointer in `params`, see parse_params(). */
    struct type     *param_types;
    uint32_t         param_count;
    /** Parameter list ends with `...`. */
    bool             variadic;
    /** Declarator is like `(*name)(...)`: name is `ptr_depth`
        pointers to function returning `fn_ret_ptr` pointers
        to type of specifiers. */
    bool             fn_ptr;
    uint16_t         fn_ret_ptr;
    /** Its parameters, see fn_signature(). */
    const char      *fn_sig;
    /** Declarator is like `(*(*name)(...))(...)`: before the above,
        type of specifiers is replaced by function returning
        `fn_wrap_ptr[i]` pointers to it, from the last to the
        first, so pointers to functions return pointers to
        functions. */
    uint16_t         fn_wraps;
    uint16_t         fn_wrap_ptr[8];
    const char      *fn_wrap_sig[8];
    /** Declarator is like `(*name)[N][M]`: pointer to array
        of `row_ret_ptr` pointers to type of specifiers. */
    uint16_t         row_count;
    int32_t          row_dims[parse_max_array_dims];
    uint16_t         row_ret_ptr;
    /** Name of symbol, `f(void) __asm__ ("g")` (GNU). */
    char             asm_name[128];
    /** Size of variable length array `T a[n]`, which first
        dimension is -1 then. NULL for other declarators. */
    struct ast_node *vla;
};

static void declarator_free_params(struct declarator *d)
{
    if (d->params) {
        ast_node_cleanup(d->params);
    }
    for (uint32_t i = 0; i < d->param_count; ++i) {
        type_free(&d->param_types[i]);
    }
    if (d->param_types) {
        weak_free(d->param_types);
    }
    d->params      = NULL;
    d->param_types = NULL;
    d->param_count = 0;
    d->is_fn       = 0;
}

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

/* GNU `typeof (expr)` or `typeof (type)`. */
static bool is_typeof(struct token *t)
{
    return t->type == TOK_SYMBOL && (
        !strcmp(t->data, "typeof") ||
        !strcmp(t->data, "__typeof") ||
        !strcmp(t->data, "__typeof__"));
}

/* GNU `__auto_type x = init`. */
static bool is_auto_type(struct token *t)
{
    return t->type == TOK_SYMBOL && !strcmp(t->data, "__auto_type");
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
    case TOK_BUILTIN_VA_LIST:
        return 1;
    /* `__extension__ long long x` or `__extension__ ({ ... })`. */
    case TOK_EXTENSION:
        return t + 1 < tok_end && is_decl_start(t + 1);
    case TOK_SYMBOL:
        return is_typedef_name(t) || is_typeof(t) || is_auto_type(t);
    default:
        return 0;
    }
}

static void skip_parenthesized()
{
    uint32_t depth = 0;

    require_char('(');
    while (depth > 0 || !is_char(')')) {
        if (is(TOK_EOF)) {
            require_char(')');
        }
        if (is_char('(')) { ++depth; }
        if (is_char(')')) { --depth; }
        peek_next();
    }
    require_char(')');
}

/* GNU attributes, which have an effect. Other ones are ignored. */
enum gnu_attr {
    /** Declaration is not reported as unused. */
    ATTR_UNUSED     = 1 << 0,
    /** `extern inline` function definition is only an inline
        version of external function, see parse_external_decl(). */
    ATTR_GNU_INLINE = 1 << 1,
    /** Union is passed as its first member, see
        transparent_union(). */
    ATTR_TRANSPARENT_UNION = 1 << 2,
    /** Members of structure are not aligned. */
    ATTR_PACKED = 1 << 3,
};

/* Balanced braces with everything inside. */
static void skip_braced()
{
    uint32_t depth = 0;

    require_char('{');
    while (depth > 0 || !is_char('}')) {
        if (is(TOK_EOF)) {
            require_char('}');
        }
        if (is_char('{')) { ++depth; }
        if (is_char('}')) { --depth; }
        peek_next();
    }
    require_char('}');
}

/* Function of the last parsed __attribute__ ((cleanup (fn))). */
static struct token *attr_cleanup;
static void parse_type_name(struct type *out);

/* Where attributes of symbol are collected to. */
static struct sym_attr *attr_sym;

static bool attr_is(struct token *t, const char *name)
{
    size_t len = strlen(name);

    if (!strcmp(t->data, name)) {
        return 1;
    }
    /* `__name__`. */
    return strlen(t->data) == len + 4 && !strncmp(t->data, "__", 2) &&
           !strncmp(t->data + 2, name, len) && !strcmp(t->data + 2 + len, "__");
}

/* String argument of attribute at current token: `section ("a" "b")`. */
static void attr_string(char *out, size_t size)
{
    out[0] = '\0';
    for (uint32_t i = 2; peek_ahead(i)->type == TOK_STRING_LITERAL; ++i) {
        struct token *t   = peek_ahead(i);
        char         *buf = weak_calloc(strlen(t->data) + 1, 1);
        unescape(t, buf);
        if (strlen(out) + strlen(buf) >= size) {
            weak_compile_error(t->line_no, t->col_no, "Too long argument of attribute");
        }
        strcat(out, buf);
        weak_free(buf);
    }
}

/* Alignment in parentheses after `aligned` or `_Alignas`: constant
   or type (C11, 6.7.5). Current token is not changed. */
static uint64_t parse_alignment()
{
    struct token *start = tok_begin;
    struct token *loc   = peek_next();
    uint64_t      size  = 0;
    uint64_t      align = 0;

    require_char('(');
    if (is_decl_start(peek_current())) {
        struct type t = {0};
        parse_type_name(&t);
        type_layout(&t, loc, &size, &align);
        type_free(&t);
    } else {
        align = (uint64_t) parse_const_expr();
    }
    require_char(')');
    if (align & (align - 1)) {
        weak_compile_error(loc->line_no, loc->col_no, "Alignment is not a power of two");
    }
    tok_begin = start;
    return align;
}

/* Number of bytes in parentheses after `vector_size`. Current
   token is not changed. */
static uint64_t parse_vector_size()
{
    struct token *start = tok_begin;
    struct token *loc   = peek_next();

    require_char('(');
    int64_t size = parse_const_expr();
    require_char(')');
    if (size <= 0) {
        weak_compile_error(loc->line_no, loc->col_no, "Invalid size of vector");
    }
    tok_begin = start;
    return (uint64_t) size;
}

/* Attributes, which are properties of symbol. */
static void gnu_symbol_attribute(struct token *t, struct sym_attr *out)
{
    struct sym_attr attr = {0};
    bool            args = tok_is(peek_ahead(1), '(');

    if (attr_is(t, "section") && args) {
        attr_string(attr.section, sizeof (attr.section));
    } else if (attr_is(t, "alias") && args) {
        attr_string(attr.alias, sizeof (attr.alias));
    } else if (attr_is(t, "aligned")) {
        /* The biggest alignment of target, if it is not given. */
        attr.align = args ? parse_alignment() : 16;
    } else if (attr_is(t, "vector_size") && args) {
        attr.vector_size = parse_vector_size();
    } else if (attr_is(t, "weak")) {
        attr.weak = 1;
    } else if (attr_is(t, "used")) {
        attr.used = 1;
    } else if (attr_is(t, "visibility") && args) {
        char v[32];
        attr_string(v, sizeof (v));
        attr.hidden = !strcmp(v, "hidden") || !strcmp(v, "internal");
    } else {
        return;
    }
    sym_attr_merge(out, &attr);
}

static uint32_t gnu_attribute(struct token *t)
{
    if (t->type != TOK_SYMBOL) {
        return 0;
    }
    if (attr_sym) {
        gnu_symbol_attribute(t, attr_sym);
    }
    if (!strcmp(t->data, "unused") ||
        !strcmp(t->data, "__unused__") ||
        !strcmp(t->data, "maybe_unused") ||
        !strcmp(t->data, "__maybe_unused__")) {
        return ATTR_UNUSED;
    }
    if (!strcmp(t->data, "gnu_inline") ||
        !strcmp(t->data, "__gnu_inline__")) {
        return ATTR_GNU_INLINE;
    }
    if (!strcmp(t->data, "transparent_union") ||
        !strcmp(t->data, "__transparent_union__")) {
        return ATTR_TRANSPARENT_UNION;
    }
    if (!strcmp(t->data, "packed") || !strcmp(t->data, "__packed__")) {
        return ATTR_PACKED;
    }
    if ((!strcmp(t->data, "cleanup") || !strcmp(t->data, "__cleanup__")) &&
        tok_is(peek_ahead(1), '(') && peek_ahead(2)->type == TOK_SYMBOL) {
        attr_cleanup = peek_ahead(2);
    }
    return 0;
}

/* GNU attributes and asm labels. Known attributes are returned,
   see enum gnu_attr:

     __attribute__ ((unused)) int x __asm__ ("y"); */
static uint32_t skip_gnu_attributes()
{
    uint32_t attrs = 0;

    while (is(TOK_ATTRIBUTE) || is(TOK_ASM)) {
        bool attribute = peek_next()->type == TOK_ATTRIBUTE;
        while (is_type_qualifier(peek_current()->type)) {
            peek_next();
        }

        /* Attribute names are inside of double parentheses:
           __attribute__ ((unused, aligned (8))). */
        uint32_t depth = 0;
        require_char('(');
        while (depth > 0 || !is_char(')')) {
            if (is(TOK_EOF)) {
                require_char(')');
            }
            if (is_char('(')) { ++depth; }
            if (is_char(')')) { --depth; }
            if (attribute && depth == 1) {
                attrs |= gnu_attribute(peek_current());
            }
            peek_next();
        }
        require_char(')');
    }

    return attrs;
}

static void parse_declarator(struct declarator *d, bool abstract);
static void parse_declarator_suffix(struct declarator *d);
static void parse_decl_spec(struct decl_spec *spec);
static void decl_spec_free(struct decl_spec *spec);
static void type_of(struct type *out, struct decl_spec *spec, struct declarator *d);

static struct ast_node *make_decl(
    struct type     *t,
    struct token    *name,
    struct ast_node *body,
    struct token   **dims_loc,
    uint32_t         line_no,
    uint32_t         col_no
);

/* Fields of structure (C11, 6.7.2.1). */
static struct ast_node *parse_struct_body(struct token *start, struct tag *tag)
{
    ast_array_t decls = {0};

    require_char('{');

    tag_reset_members(tag);
    tag->size = 0;
    tag->bits = 0;
    tag->align = 1;
    tag->complete = 0;
    ++struct_body_depth;

    while (!is_char('}')) {
        /* Empty member (GNU). */
        if (accept(TOK_SEMICOLON)) {
            continue;
        }
        if (is(TOK_STATIC_ASSERT)) {
            parse_static_assert();
            continue;
        }

        struct decl_spec spec = {0};
        parse_decl_spec(&spec);

        if (spec.is_typedef || spec.is_static || spec.is_extern || spec.is_thread_local) {
            weak_compile_error(spec.line_no, spec.col_no, "Storage class is not allowed for field");
        }

        /* Nested structure declaration. */
        bool anonymous = spec.struct_decl && spec.type.type_name &&
                         !strncmp(spec.type.type_name, "__anon_struct_", 14);
        if (spec.struct_decl) {
            vector_push_back(decls, spec.struct_decl);
            spec.struct_decl = NULL;
        }

        if (is_char(';')) {
            struct token *t = peek_next();
            if (anonymous) {
                tag_add_anonymous(tag, tag_lookup(spec.type.type_name), t);
            }
            decl_spec_free(&spec);
            continue;
        }

        do {
            struct declarator d = {0};

            /* Unnamed bit-field `int :32;`. */
            if (is_char(':')) {
                struct token *colon = peek_next();
                int32_t       width = parse_const_expr();
                if (width < 0) {
                    weak_compile_error(colon->line_no, colon->col_no, "Negative width of bit-field");
                }
                if (!data_type_is_integral(spec.type.dt) && spec.type.dt != D_T_BOOL) {
                    weak_compile_error(colon->line_no, colon->col_no, "Bit-field has non-integer type");
                }
                tag_add_bitfield(tag, NULL, &spec.type, (uint32_t) width, colon);
                continue;
            }

            parse_declarator(&d, /*abstract=*/0);

            if (d.is_fn) {
                weak_compile_error(d.name->line_no, d.name->col_no, "Field cannot be a function");
            }

            struct type t = {0};
            type_of(&t, &spec, &d);

            if (tag_member(tag, d.name->data)) {
                weak_compile_error(d.name->line_no, d.name->col_no, "Duplicate member `%s`", d.name->data);
            }

            /* Bit-field is not declared in AST, it is a part of
               storage unit. */
            if (accept(TOK_COLON)) {
                struct token *colon = peek_current();
                int32_t       width = parse_const_expr();
                if (t.ptr_depth > 0 || t.dims_count > 0 ||
                    !(data_type_is_integral(t.dt) || t.dt == D_T_BOOL)) {
                    weak_compile_error(d.name->line_no, d.name->col_no, "Bit-field `%s` has non-integer type", d.name->data);
                }
                if (width < 0) {
                    weak_compile_error(colon->line_no, colon->col_no, "Negative width of bit-field");
                }
                tag_add_bitfield(tag, d.name->data, &t, (uint32_t) width, d.name);
                type_free(&t);
                continue;
            }

            bool     is_packed = d.attrs & ATTR_PACKED;
            uint64_t aligned   = d.sym.align > spec.sym.align ? d.sym.align : spec.sym.align;

            /* Flexible array member `T a[]` or `T a[0]` (GNU) has
               no size, it is not declared in AST. */
            if (t.dims_count > 0 && t.dims[0] <= 0) {
                t.dims[0] = 0;
                tag_add_member(tag, d.name->data, &t, is_packed, aligned, d.name);
                type_free(&t);
                continue;
            }

            tag_add_member(tag, d.name->data, &t, is_packed, aligned, d.name);
            vector_push_back(decls, make_decl(&t, d.name, NULL, d.dims_loc, spec.line_no, spec.col_no));
            type_free(&t);
        } while (accept(TOK_COMMA));

        require_char(';');
        decl_spec_free(&spec);
    }

    require_char('}');
    --struct_body_depth;

    tag->size = align_up(tag->size, tag->align);
    tag->complete = 1;

    return ast_compound_init(decls.count, decls.data, start->line_no, start->col_no);
}

/* Whether attributes after structure body at current token
   have `packed`. Layout of members depends on it. */
static bool is_packed_after_body()
{
    struct token *start = tok_begin;
    skip_braced();
    struct sym_attr *outer = attr_sym;
    attr_sym = NULL;
    uint32_t attrs = skip_gnu_attributes();
    attr_sym  = outer;
    tok_begin = start;
    return attrs & ATTR_PACKED;
}

/* struct s { ... } __attribute__ ((aligned (N))); */
static void tag_set_align(struct tag *tag, uint64_t align)
{
    if (align > tag->align) {
        tag->align = align;
        tag->size  = align_up(tag->size, align);
    }
}

static void parse_struct_spec(struct decl_spec *spec)
{
    struct token *start    = peek_next();
    bool          is_union = start->type == TOK_UNION;

    /* Attributes of type, not of declared symbols. */
    struct sym_attr *outer = attr_sym;
    struct sym_attr  sym   = {0};

    attr_sym = &sym;
    uint32_t attrs = skip_gnu_attributes();
    spec->attrs |= attrs;

    char *name = NULL;

    if (is(TOK_SYMBOL)) {
        name = strdup(peek_next()->data);
    }

    if (is_char('{')) {
        if (!name) {
            char buf[64] = {0};
            snprintf(buf, sizeof (buf), "__anon_struct_%u", ++anon_struct_idx);
            name = strdup(buf);
        }
        struct tag *tag = tag_declare(name, is_union);
        /* Definition in inner scope hides the outer one. */
        if (tag->complete) {
            tag = weak_calloc(1, sizeof (struct tag));
            tag->name = strdup(name);
            vector_push_back(tags, tag);
        }
        tag->is_union = is_union;
        tag->pack = (attrs & ATTR_PACKED) || is_packed_after_body() ? 1 : peek_current()->pack;
        struct ast_node *decls = parse_struct_body(start, tag);
        attr_sym = &sym;
        spec->attrs |= skip_gnu_attributes();
        tag_set_align(tag, sym.align);
        spec->struct_decl = ast_struct_decl_init(strdup(name), decls, start->line_no, start->col_no);
    } else if (!name) {
        weak_compile_error(start->line_no, start->col_no, "Structure name or body expected");
    } else {
        /* Forward declaration or reference. */
        (void) tag_declare(name, is_union);
    }
    attr_sym = outer;

    spec->type.dt = D_T_STRUCT;
    spec->type.type_name = name;
}

/* Type of `enum __attribute__ ((packed))` is the smallest one,
   which its constants fit in. */
static enum data_type packed_enum_type(int64_t min, int64_t max)
{
    if (min >= 0) {
        return max <= UINT8_MAX ? D_T_UCHAR : max <= UINT16_MAX ? D_T_USHORT : D_T_INT;
    }
    return min >= INT8_MIN && max <= INT8_MAX ? D_T_CHAR : min >= INT16_MIN && max <= INT16_MAX ? D_T_SHORT : D_T_INT;
}

/* Enumeration constants are replaced with their values
   (C11, 6.7.2.2), so enum itself is just int, unless it is packed.
   Type of named one is kept as typedef `enum <name>`. */
static void parse_enum_spec(struct decl_spec *spec)
{
    require_token(TOK_ENUM);

    /* Attribute `packed` is not one of declared object. */
    uint32_t attrs = skip_gnu_attributes();
    char     key[256] = {0};
    bool     has_name = is(TOK_SYMBOL);

    if (has_name) {
        snprintf(key, sizeof (key), "enum %s", peek_next()->data);
    }

    spec->type.dt = D_T_INT;

    if (is_char('{')) {
        int32_t value = 0;
        int64_t min   = 0;
        int64_t max   = 0;

        require_char('{');
        while (!is_char('}')) {
            struct token *name = require_token(TOK_SYMBOL);

            /* GNU: `A __attribute__ ((deprecated)) = 1`. */
            skip_gnu_attributes();

            if (accept(TOK_ASSIGN)) {
                value = parse_const_expr();
            }

            min = value < min ? value : min;
            max = value > max ? value : max;
            ident_put(name->data, IDENT_ENUM_CONST)->value = value++;

            if (!accept(TOK_COMMA)) {
                break;
            }
        }
        require_char('}');
        attrs |= skip_gnu_attributes();

        if (attrs & ATTR_PACKED) {
            spec->type.dt = packed_enum_type(min, max);
        }
        if (has_name) {
            ident_put_typed(key, IDENT_TYPEDEF, &spec->type);
        }
    } else if (!has_name) {
        struct token *t = peek_current();
        weak_compile_error(t->line_no, t->col_no, "Enumeration name or body expected");
    } else {
        struct ident *id = ident_lookup(key);
        if (id) {
            spec->type.dt = id->type.dt;
        }
    }
    spec->attrs |= attrs & ~(uint32_t) ATTR_PACKED;
}

/* Declaration specifiers (C11, 6.7).

   Supported types and their representation:
     void                              -> void
     char, signed char                 -> char
     unsigned char                     -> unsigned char
     short, unsigned short             -> short, unsigned short
     int, signed, unsigned             -> int, unsigned int
     long, long long and unsigned ones -> long, unsigned long
     float                             -> float
     double, long double               -> double
     _Bool                             -> bool
     struct                            -> struct
     enum                              -> int */
static void parse_type_name(struct type *out);
static struct ast_node *parse_expr();
static bool expr_type(struct ast_node *ast, struct type *out);

/* Name of function, maybe in parentheses, is not converted to
   pointer, when it is operand of `sizeof` or `typeof` (C11,
   6.3.2.1.4).

   \return End of such operand, or NULL if next tokens are not
           only a name of function. */
static struct token *fn_name_operand_end()
{
    uint32_t depth = 0;
    while (tok_is(peek_ahead(depth), '(')) {
        ++depth;
    }

    struct token *name = peek_ahead(depth);
    if (name->type != TOK_SYMBOL) {
        return NULL;
    }
    for (uint32_t i = 1; i <= depth; ++i) {
        if (!tok_is(peek_ahead(depth + i), ')')) {
            return NULL;
        }
    }

    struct ident *id = ident_lookup(name->data);
    return id && id->kind == IDENT_FUNCTION ? tok_begin + 2 * depth + 1 : NULL;
}

/* GNU `typeof (expr)` or `typeof (type)`. Expression is not
   evaluated. */
static void parse_typeof(struct type *out)
{
    struct token *t = peek_next();

    require_char('(');
    struct token *fn_end = fn_name_operand_end();
    if (is_decl_start(peek_current())) {
        parse_type_name(out);
    } else {
        struct ast_node *e     = parse_expr();
        bool             is_fn = fn_end && tok_begin == fn_end;
        if (!expr_type(e, out)) {
            weak_compile_error(t->line_no, t->col_no, "Cannot take type of expression");
        }
        /* Name is borrowed by expr_type(). */
        out->type_name = out->type_name ? strdup(out->type_name) : NULL;
        ast_node_cleanup(e);
        if (is_fn && type_is_fn(out)) {
            out->ptr_depth = 0;
        }
    }
    require_char(')');
}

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

    struct sym_attr *outer = attr_sym;
    attr_sym = &spec->sym;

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
        case TOK_IMAGINARY: parse_error_unsupported(t, "Complex types");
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
            if (!any && is_typeof(t)) {
                parse_typeof(&spec->type);
                ++n_tagged;
                break;
            }
            if (!any && is_auto_type(t)) {
                spec->is_auto_type = 1;
                ++n_tagged;
                peek_next();
                break;
            }
            if (any || !is_typedef_name(t)) {
                goto out;
            }
            ++n_tagged;
            type_copy(&spec->type, &ident_lookup(t->data)->type);
            spec->typedef_name = t->data;
            peek_next();
            break;
        }
        case TOK_CONST:
        case TOK_VOLATILE:
        case TOK_RESTRICT:
        case TOK_NORETURN:
        case TOK_AUTO:
        case TOK_REGISTER: /* Fall through. */
            /* Have no effect on generated code. */
            peek_next();
            break;
        case TOK_ATOMIC:
            if (tok_is(peek_ahead(1), '(')) {
                parse_error_unsupported(t, "Atomic type specifiers");
            }
            peek_next();
            break;
        case TOK_ALIGNAS: {
            uint64_t align = parse_alignment();
            if (align > spec->sym.align) {
                spec->sym.align = align;
            }
            peek_next();
            skip_parenthesized();
            break;
        }
        case TOK_ATTRIBUTE:
        case TOK_ASM:
            spec->attrs |= skip_gnu_attributes();
            break;
        case TOK_EXTENSION:
            peek_next();
            break;
        case TOK_BUILTIN_VA_LIST: {
            /* Layout of va_list is defined by prelude of compiler
               driver, see compiler/compiler.c. Without it only
               pointers to variable arguments can be passed. */
            struct ident *va = ident_lookup(VA_LIST_TYPEDEF);
            ++n_tagged;
            if (va && va->kind == IDENT_TYPEDEF) {
                type_copy(&spec->type, &va->type);
            } else {
                spec->type.dt = D_T_VOID;
                spec->type.ptr_depth = 1;
            }
            peek_next();
            break;
        }
        case TOK_TYPEDEF:      spec->is_typedef      = 1; peek_next(); break;
        case TOK_STATIC:       spec->is_static       = 1; peek_next(); break;
        case TOK_EXTERN:       spec->is_extern       = 1; peek_next(); break;
        case TOK_THREAD_LOCAL: spec->is_thread_local = 1; peek_next(); break;
        case TOK_INLINE:       spec->is_inline = 1;       peek_next(); break;
        default:
            goto out;
        }
    }

out:
    attr_sym = outer;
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

    if (invalid) {
        weak_compile_error(start->line_no, start->col_no, "Invalid combination of type specifiers");
    }

    if (n_kinds == 0) {
        weak_compile_error(start->line_no, start->col_no, "Type specifier expected, got `%s`",
            tok_to_string(peek_current()->type));
    }

    if (n_void)                               { spec->type.dt = D_T_VOID; }
    else if (n_char)                          { spec->type.dt = n_unsigned ? D_T_UCHAR  : D_T_CHAR; }
    else if (n_short)                         { spec->type.dt = n_unsigned ? D_T_USHORT : D_T_SHORT; }
    else if (n_long && !long_double)          { spec->type.dt = n_unsigned ? D_T_ULONG  : D_T_LONG; }
    else if (n_int || n_signed || n_unsigned) { spec->type.dt = n_unsigned ? D_T_UINT   : D_T_INT; }
    else if (n_double)                        { spec->type.dt = D_T_DOUBLE; }
    else if (n_float)                         { spec->type.dt = D_T_FLOAT; }
    else if (n_bool)                          { spec->type.dt = D_T_BOOL; }
}

static void decl_spec_free(struct decl_spec *spec)
{
    type_free(&spec->type);
    ast_node_cleanup(spec->struct_decl);
    spec->struct_decl = NULL;
}

static struct ast_node *parse_params(struct declarator *fn);
static bool             is_identifier_list();
static struct ast_node *parse_identifier_list(struct declarator *fn);
static bool is_assign_op(enum token_type t);
static struct ast_node *cast_to_type(struct ast_node *e, struct type *t, struct token *loc);

/* Declarator (C11, 6.7.6). Abstract declarator have no name. */
static void parse_declarator_inner(struct declarator *d, bool abstract);

static void parse_declarator(struct declarator *d, bool abstract)
{
    struct sym_attr *outer = attr_sym;
    struct sym_attr  sym   = {0};

    attr_sym = &sym;
    parse_declarator_inner(d, abstract);
    attr_sym = outer;
    /* `(*name)` is declarator inside of declarator. */
    sym_attr_merge(&d->sym, &sym);
}

static void parse_declarator_inner(struct declarator *d, bool abstract)
{
    memset(d, 0, sizeof (*d));

    d->attrs = skip_gnu_attributes();

    while (accept(TOK_STAR)) {
        ++d->ptr_depth;
        while (is_type_qualifier(peek_current()->type) || is(TOK_ATOMIC) || is(TOK_ATTRIBUTE)) {
            if (is(TOK_ATTRIBUTE)) {
                d->attrs |= skip_gnu_attributes();
            } else {
                peek_next();
            }
        }
    }

    struct token *t = peek_current();

    /* Parenthesized declarator: `(*name)(params)`, `(*name[N])(params)`,
       `(name)`. */
    struct token *next = peek_ahead(1);
    if (tok_is(t, '(') && (tok_is(next, '*') ||
        /* `(__attribute__ ((ms_abi)) *name)(params)`. */
        next->type == TOK_ATTRIBUTE ||
        /* `int f(int (name))`. */
        (next->type == TOK_SYMBOL && !is_typedef_name(next) && tok_is(peek_ahead(2), ')')) ||
        (!abstract && (tok_is(next, '(') || (next->type == TOK_SYMBOL && !is_typedef_name(next)))))) {
        struct declarator inner   = {0};
        struct declarator outer   = {0};
        uint16_t          ret_ptr = d->ptr_depth;

        peek_next();
        parse_declarator(&inner, abstract);
        require_char(')');
        parse_declarator_suffix(&outer);
        inner.attrs |= d->attrs | outer.attrs;

        if (!outer.is_fn && outer.dims_count > 0) {
            if (inner.ptr_depth == 0 || inner.vla || inner.is_fn || inner.fn_ptr || inner.row_count) {
                parse_error_unsupported(t, "Declarators of pointers to arrays of this kind");
            }
            *d = inner;
            --d->ptr_depth;
            d->row_count   = outer.dims_count;
            d->row_ret_ptr = ret_ptr;
            memcpy(d->row_dims, outer.dims, outer.dims_count * sizeof (int32_t));
            return;
        }

        if (!outer.is_fn) {
            /* `int (*p)` is `int *p`. */
            *d = inner;
            d->ptr_depth += ret_ptr;
            return;
        }

        /* `int (f)(int)` is `int f(int)`, name in parentheses is not
           expanded as function-like macro. */
        if (inner.name && inner.ptr_depth == 0 && inner.dims_count == 0 && !inner.vla &&
            !inner.is_fn && !inner.fn_ptr && !inner.row_count) {
            uint32_t attrs = inner.attrs;
            *d = outer;
            d->name      = inner.name;
            d->attrs     = attrs;
            d->ptr_depth = ret_ptr;
            return;
        }

        const char *sig = fn_signature(outer.param_types, outer.param_count);
        declarator_free_params(&outer);

        /* `(*(*name)(...))(...)`: inner declarator is already pointer
           to function, which returns `ret_ptr` pointers to function. */
        if (inner.fn_ptr) {
            if (inner.fn_wraps == sizeof (inner.fn_wrap_ptr) / sizeof (*inner.fn_wrap_ptr)) {
                parse_error_unsupported(t, "Declarators of functions nested so deep");
            }
            *d = inner;
            d->fn_wrap_sig[d->fn_wraps]   = sig;
            d->fn_wrap_ptr[d->fn_wraps++] = ret_ptr;
            return;
        }

        *d = inner;
        d->fn_ptr     = 1;
        d->fn_ret_ptr = ret_ptr;
        d->fn_sig     = sig;
        return;
    }

    /* Specifiers are consumed, so this is declared name, even if it
       hides typedef: `int f(uint phandle)`. */
    if (t->type == TOK_SYMBOL) {
        d->name = peek_next();
    } else if (!abstract) {
        weak_compile_error(t->line_no, t->col_no, "Identifier expected, got `%s`", tok_to_string(t->type));
    }

    parse_declarator_suffix(d);
}

/* Array and function suffixes of declarator. */
static void parse_declarator_suffix(struct declarator *d)
{
    struct token *t = NULL;

    while (1) {
        t = peek_current();

        if (tok_is(t, '[')) {
            if (d->is_fn) {
                weak_compile_error(t->line_no, t->col_no, "Function cannot return array");
            }
            if (d->dims_count == parse_max_array_dims) {
                weak_compile_error(t->line_no, t->col_no, "Too many array dimensions");
            }

            peek_next();
            while (is_type_qualifier(peek_current()->type) || is(TOK_STATIC)) {
                peek_next();
            }

            struct token *size_tok = peek_current();
            int32_t       size     = -1;

            if (!is_char(']')) {
                struct ast_node *e = parse_conditional();
                int64_t          v = 0;
                if (const_eval(e, &v)) {
                    size = (int32_t) v;
                    ast_node_cleanup(e);
                } else if (d->dims_count == 0 && scope_depth > 0 && struct_body_depth == 0) {
                    d->vla = e;
                    d->dims_loc[d->dims_count] = size_tok;
                    d->dims[d->dims_count++] = -1;
                    require_char(']');
                    continue;
                } else {
                    weak_compile_error(size_tok->line_no, size_tok->col_no,
                        "Integer constant expression expected");
                }
                /* Zero-length array is allowed (GNU), as member it is
                   flexible array member. */
                if (size < 0) {
                    weak_compile_error(size_tok->line_no, size_tok->col_no, "Array size must not be negative");
                }
            } else if (d->dims_count > 0) {
                weak_compile_error(t->line_no, t->col_no, "Only first array dimension may be omitted");
            }

            d->dims_loc[d->dims_count] = size_tok;
            d->dims[d->dims_count++] = size;
            require_char(']');
            continue;
        }

        if (tok_is(t, '(')) {
            if (d->is_fn) {
                weak_compile_error(t->line_no, t->col_no, "Function cannot return function");
            }
            if (d->dims_count > 0) {
                weak_compile_error(t->line_no, t->col_no, "Array of functions declared");
            }

            peek_next();
            d->is_fn = 1;
            if (is_identifier_list()) {
                d->params = parse_identifier_list(d);
                break;
            }
            d->params = parse_params(d);
            require_char(')');
            continue;
        }

        /* Asm label is the name of symbol. */
        if (is(TOK_ASM)) {
            peek_next();
            require_char('(');
            d->asm_name[0] = '\0';
            while (is(TOK_STRING_LITERAL)) {
                struct token *str = peek_next();
                strncat(d->asm_name, str->data, sizeof (d->asm_name) - strlen(d->asm_name) - 1);
            }
            require_char(')');
            continue;
        }

        if (is(TOK_ATTRIBUTE)) {
            d->attrs |= skip_gnu_attributes();
            continue;
        }

        break;
    }
}

/* Type of declared entity: specifiers + declarator. */
static void type_of(struct type *out, struct decl_spec *spec, struct declarator *d)
{
    if (spec->is_auto_type) {
        parse_error_unsupported(peek_current(), "`__auto_type` outside of local declarations");
    }

    /* `T *p __attribute__ ((vector_size (N)))` is pointer to vector. */
    struct type base     = {0};
    uint64_t    vec_size = d->sym.vector_size ? d->sym.vector_size : spec->sym.vector_size;
    type_copy(&base, &spec->type);
    if (vec_size > 0) {
        vector_type_make(&base, vec_size, d->name ? d->name : peek_current());
    }

    if (d->fn_ptr) {
        struct type ret = {0};
        type_copy(&ret, &base);
        /* Functions returning pointers to functions. */
        for (uint16_t i = d->fn_wraps; i > 0; --i) {
            struct type fn = {0};
            ret.ptr_depth += d->fn_wrap_ptr[i - 1];
            if (ret.dims_count > 0) {
                parse_error_unsupported(d->name ? d->name : peek_current(), "Functions returning arrays");
            }
            fn_type_make(&fn, &ret, d->fn_wrap_sig[i - 1]);
            type_free(&ret);
            ret = fn;
        }
        ret.ptr_depth += d->fn_ret_ptr;
        if (ret.dims_count > 0) {
            parse_error_unsupported(d->name ? d->name : peek_current(), "Functions returning arrays");
        }
        fn_type_make(out, &ret, d->fn_sig);
        type_free(&ret);
    } else if (d->row_count > 0) {
        struct type array = {0};
        type_copy(&array, &base);
        if (array.dims_count > 0) {
            parse_error_unsupported(d->name ? d->name : peek_current(), "Pointers to arrays of typedef'ed arrays");
        }
        array.ptr_depth += d->row_ret_ptr;
        array.dims_count = d->row_count;
        memcpy(array.dims, d->row_dims, d->row_count * sizeof (int32_t));
        row_type_make(out, &array);
        type_free(&array);
    } else if (base.dims_count > 0 && d->ptr_depth > 0) {
        /* `T *p` with typedef'ed array T is pointer to array,
           not array of pointers. */
        row_type_make(out, &base);
        out->ptr_depth += d->ptr_depth - 1;
    } else {
        type_copy(out, &base);
        out->ptr_depth += d->ptr_depth;
    }
    if (d->fn_ptr || d->row_count > 0) {
        out->ptr_depth += d->ptr_depth;
    }
    type_free(&base);

    if (d->ptr_depth > 0 || d->fn_ptr || d->row_count > 0) {
        out->align = 0;
    }

    /* Declarator dimensions are outer to the dimensions
       of typedef'ed array type. */
    if (out->dims_count + d->dims_count > parse_max_array_dims) {
        weak_compile_error(spec->line_no, spec->col_no, "Too many array dimensions");
    }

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

    if (spec.is_typedef || spec.is_static || spec.is_extern || spec.is_thread_local) {
        weak_compile_error(spec.line_no, spec.col_no, "Storage class is not allowed in type name");
    }

    parse_declarator(&d, /*abstract=*/1);

    if (d.name) {
        weak_compile_error(d.name->line_no, d.name->col_no, "Unexpected identifier in type name");
    }
    if (d.is_fn) {
        parse_error_unsupported(peek_current(), "Function types in type names");
    }

    type_of(out, &spec, &d);
    decl_spec_free(&spec);
}

/* Object of such type may be only declared, as
   `extern struct s x;`, only its address is used then. */
static bool type_is_incomplete_struct(struct type *t)
{
    if (t->dt != D_T_STRUCT || t->ptr_depth > 0 || !t->type_name) {
        return 0;
    }
    struct tag *tag = tag_lookup(t->type_name);
    return !tag || !tag->complete;
}

static struct ast_node *make_decl_node(
    struct type     *t,
    struct token    *name,
    struct ast_node *body,
    struct token   **dims_loc,
    uint32_t         line_no,
    uint32_t         col_no
) {
    /* Object of structure type is array of its bytes, members
       are accessed by offsets, see member_value(). */
    if (t->dt == D_T_STRUCT && t->ptr_depth == 0) {
        struct type bytes = { .dt = D_T_CHAR, .dims_count = 1 };
        bytes.dims[0] = type_is_incomplete_struct(t) ? 1 : type_size(t, name);
        return make_decl_node(&bytes, name, body, NULL, line_no, col_no);
    }

    char *type_name = t->type_name ? strdup(t->type_name) : NULL;

    if (t->dims_count == 0) {
        return ast_var_decl_init(t->dt, strdup(name->data), type_name, t->ptr_depth, body, line_no, col_no);
    }

    ast_array_t arity = {0};

    for (uint16_t i = 0; i < t->dims_count; ++i) {
        assert(t->dims[i] >= 0);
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

static struct ast_node *make_decl(
    struct type     *t,
    struct token    *name,
    struct ast_node *body,
    struct token   **dims_loc,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct ast_node *decl = make_decl_node(t, name, body, dims_loc, line_no, col_no);
    decl->attr_unused = cur_unused;
    return decl;
}


/* Parameter list (C11, 6.7.6.3). Array parameter is
   adjusted to pointer. */
/* Parse declarator of parameter and add it to parameters of `fn`. */
static void add_param(struct declarator *fn, ast_array_t *params, struct decl_spec *spec)
{
    struct declarator d = {0};

    parse_declarator(&d, /*abstract=*/1);
    cur_unused = ((spec->attrs | d.attrs) & ATTR_UNUSED) != 0;

    /* Function parameter is adjusted to pointer to function. */
    if (d.is_fn) {
        if (d.fn_ptr) {
            parse_error_unsupported(d.name ? d.name : peek_current(), "Functions returning pointers to functions");
        }
        d.fn_sig     = fn_signature(d.param_types, d.param_count);
        declarator_free_params(&d);
        d.fn_ptr     = 1;
        d.fn_ret_ptr = d.ptr_depth;
        d.ptr_depth  = 1;
    }

    struct type t = {0};
    type_of(&t, spec, &d);

    if (type_is_fn(&t) && t.ptr_depth == 0) {
        t.ptr_depth = 1;
    }

    /* `T a[N][M]` is `T (*a)[M]`. */
    if (t.dims_count > 1) {
        struct type row = t;
        --row.dims_count;
        memmove(row.dims, row.dims + 1, row.dims_count * sizeof (int32_t));
        row_type_make(&t, &row);
        type_free(&row);
    }

    if (t.dims_count == 1) {
        t.dims_count = 0;
        ++t.ptr_depth;
    }

    if (t.dt == D_T_VOID && t.ptr_depth == 0) {
        weak_compile_error(spec->line_no, spec->col_no, "Parameter has incomplete type `void`");
    }

    fn->param_types = weak_realloc(fn->param_types, (fn->param_count + 1) * sizeof (struct type));
    type_copy(&fn->param_types[fn->param_count++], &t);

    /* Parameters of prototype may be unnamed. */
    struct token unnamed = { .data = "" };
    struct token arg     = {0};
    char         arg_name[512];

    /* Structure is passed by address, function copies it. */
    if (t.dt == D_T_STRUCT && t.ptr_depth == 0) {
        snprintf(arg_name, sizeof (arg_name), "__arg_%s", d.name ? d.name->data : "");
        arg = d.name ? *d.name : unnamed;
        arg.data = arg_name;
        d.name = &arg;
        ++t.ptr_depth;
    }

    vector_push_back(*params, make_decl(&t, d.name ? d.name : &unnamed, NULL, NULL, spec->line_no, spec->col_no));
    cur_unused = 0;

    type_free(&t);
}

/* `f(a, b)` of old-style definition (C11, 6.9.1.6), types are
   declared after the list. */
static bool is_identifier_list()
{
    struct token *t = peek_current();

    return scope_depth == 0 && t->type == TOK_SYMBOL && !is_decl_start(t) &&
           (tok_is(peek_ahead(1), ',') || tok_is(peek_ahead(1), ')'));
}

/* int f(a, b)
     char *b;
   { ... }

   is int f(int a, char *b) { ... }. */
static struct ast_node *parse_identifier_list(struct declarator *fn)
{
    struct declarator        decls = {0};
    ast_array_t              found = {0};
    ast_array_t              list  = {0};
    vector_t(struct token *) names = {0};
    struct token            *start = peek_current();

    do {
        vector_push_back(names, require_token(TOK_SYMBOL));
    } while (accept(TOK_COMMA));

    require_char(')');

    while (is_decl_start(peek_current())) {
        struct decl_spec spec = {0};
        parse_decl_spec(&spec);
        do {
            add_param(&decls, &found, &spec);
        } while (accept(TOK_COMMA));
        decl_spec_free(&spec);
        require_char(';');
    }

    if (!is_char('{')) {
        weak_compile_error(start->line_no, start->col_no, "Names of parameters without types");
    }

    fn->param_types = weak_calloc(names.count, sizeof (struct type));

    vector_foreach(names, i) {
        struct token *name = vector_at(names, i);
        bool          ok   = 0;

        vector_foreach(found, j) {
            struct ast_node *param = vector_at(found, j);
            if (!param) {
                continue;
            }
            /* Structures are renamed by add_param(). */
            const char *s = ((struct ast_var_decl *) param->ast)->name;
            if (strcmp(!strncmp(s, "__arg_", 6) ? s + 6 : s, name->data) != 0) {
                continue;
            }
            fn->param_types[fn->param_count++] = decls.param_types[j];
            vector_push_back(list, param);
            vector_at(found, j) = NULL;
            ok = 1;
            break;
        }

        if (!ok) {
            struct type t = { .dt = D_T_INT };
            type_copy(&fn->param_types[fn->param_count++], &t);
            vector_push_back(list, make_decl(&t, name, NULL, NULL, name->line_no, name->col_no));
        }
    }

    vector_foreach(found, j) {
        struct ast_node *param = vector_at(found, j);
        if (param) {
            weak_compile_error(param->line_no, param->col_no, "Declaration of parameter, which is not in the list");
        }
    }

    weak_free(decls.param_types);
    vector_free(found);
    vector_free(names);

    return ast_compound_init(list.count, list.data, start->line_no, start->col_no);
}

static struct ast_node *parse_params(struct declarator *fn)
{
    ast_array_t list = {0};

    /* `f(void)` has no parameters. */
    if (is(TOK_VOID) && tok_is(peek_ahead(1), ')')) {
        peek_next();
    }

    while (!is_char(')')) {
        if (is(TOK_ELLIPSIS)) {
            if (list.count == 0) {
                parse_error_unsupported(peek_current(), "Variadic functions without named parameters");
            }
            peek_next();
            fn->variadic = 1;
            break;
        }

        struct decl_spec spec = {0};

        parse_decl_spec(&spec);

        if (spec.is_typedef || spec.is_static || spec.is_extern || spec.is_thread_local) {
            weak_compile_error(spec.line_no, spec.col_no, "Storage class is not allowed for parameter");
        }

        if (spec.struct_decl) {
            weak_compile_error(spec.line_no, spec.col_no, "Structure cannot be defined in parameter list");
        }

        add_param(fn, &list, &spec);
        decl_spec_free(&spec);

        if (!accept(TOK_COMMA)) {
            break;
        }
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
    for (uint16_t i = from_dim; i < t->dims_count; ++i) {
        count *= t->dims[i];
    }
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
    require_char('{');
    uint64_t span = dim == 0 && t->dims[0] < 0
                        ? UINT64_MAX
                        : elements_count(t, dim);

    *pos = first;

    while (!is_char('}')) {
        struct token *t_curr = peek_current();

        if (is_char('[') || is_char('.')) {
            parse_error_unsupported(t_curr, "Designated initializers");
        }

        if (*pos - first >= span) {
            weak_compile_error(t_curr->line_no, t_curr->col_no, "Excess elements in array initializer");
        }

        if (is_char('{')) {
            if (dim + 1 >= t->dims_count) {
                weak_compile_error(t_curr->line_no, t_curr->col_no, "Braces around scalar initializer");
            }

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

        if (!accept(TOK_COMMA)) {
            break;
        }
    }

    require_char('}');
}

static struct ast_node *zero_of(enum data_type dt, uint32_t line_no, uint32_t col_no)
{
    switch (dt) {
    case D_T_CHAR:  return ast_char_init(0, line_no, col_no);
    case D_T_FLOAT:
    case D_T_DOUBLE: return ast_float_init(0.0, line_no, col_no);
    case D_T_BOOL:  return ast_bool_init(0, line_no, col_no);
    default:        return ast_int_init(0, line_no, col_no);
    }
}

static struct ast_node *char_ptr(struct ast_node *e, struct token *loc);
static struct ast_node *sym(const char *name, struct token *loc);
static struct ast_node *int_lit(int64_t v, struct token *loc);
static struct ast_node *value_at(struct ast_node *p, struct type *t, struct token *loc);
static struct ast_node *make_copy(struct ast_node *dst, struct ast_node *src, uint64_t size, struct token *loc);
static struct ast_node *convert_to(struct ast_node *e, struct type *to, struct token *loc);

/* name[i1][i2]...[iN] = value */
static struct ast_node *make_elem_store(
    struct type     *t,
    const char      *name,
    uint64_t         idx,
    struct ast_node *value,
    uint32_t         line_no,
    uint32_t         col_no
) {
    ast_array_t indices = {0};

    /* Element of multidimensional array is stored by offset:
       *(T *) ((char *) name + idx * sizeof (T)). */
    if (t->dims_count > 1) {
        struct token     loc  = { .line_no = line_no, .col_no = col_no };
        struct type      elem = *t;
        elem.dims_count = 0;
        uint64_t         size = (uint64_t) type_size(&elem, &loc);
        struct ast_node *p    = ast_binary_init(
            TOK_PLUS, char_ptr(sym(name, &loc), &loc), int_lit((int64_t) (idx * size), &loc), line_no, col_no
        );
        return ast_binary_init(TOK_ASSIGN, value_at(p, &elem, &loc), value, line_no, col_no);
    }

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
    uint32_t     line_no,
    uint32_t     col_no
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
     a[3] = 0; */
/* Values of array initializer, size of array of unknown
   size is set according to it. */
static bool type_is_char_array(struct type *t)
{
    return t->ptr_depth == 0 && t->dims_count == 1 && (t->dt == D_T_CHAR || t->dt == D_T_UCHAR);
}

/* Array of wide characters initialized by u"..." or L"...". */
static bool is_wide_init(struct type *t)
{
    return is(TOK_WIDE_STRING_LITERAL) && t->ptr_depth == 0 && t->dims_count == 1 &&
           data_type_is_integral(t->dt) && data_type_size[t->dt] == wide_size(peek_current());
}

/* String literal initializing array of characters may be
   enclosed in braces (C11, 6.7.9.14):

     char s[] = { "..." };

   \return Whether opening brace of such initializer is taken,
           see end_braced_string(). */
static bool accept_braced_string(struct type *t)
{
    if (!is_char('{')) {
        return 0;
    }

    struct token *str  = peek_ahead(1);
    bool          wide = str->type == TOK_WIDE_STRING_LITERAL;

    if (wide ? t->ptr_depth > 0 || t->dims_count != 1 || !data_type_is_integral(t->dt)
             : str->type != TOK_STRING_LITERAL || !type_is_char_array(t)) {
        return 0;
    }

    /* Literal may be a part of expression, like { "abc"[0] }. */
    uint32_t i = 1;
    while (peek_ahead(i)->type == TOK_STRING_LITERAL || peek_ahead(i)->type == TOK_WIDE_STRING_LITERAL) {
        ++i;
    }
    if (tok_is(peek_ahead(i), ',')) {
        ++i;
    }
    if (!tok_is(peek_ahead(i), '}')) {
        return 0;
    }

    require_char('{');
    return 1;
}

static void end_braced_string()
{
    accept(TOK_COMMA);
    require_char('}');
}

static void parse_array_init_values(struct type *t, init_list_t *out)
{
    struct token *start = peek_current();
    init_list_t   list  = {0};
    uint64_t      count = 0;

    if (t->ptr_depth == 0 && t->dt == D_T_STRUCT) {
        parse_error_unsupported(start, "Initializers of structure arrays");
    }

    bool braced = accept_braced_string(t);

    if (is_wide_init(t)) {
        uint64_t *chars = NULL;

        count = parse_wide_chars(&chars);
        for (uint64_t i = 0; i < count; ++i) {
            struct init_elem e = { .idx = i, .value = ast_int_init(chars[i], start->line_no, start->col_no) };
            vector_push_back(list, e);
        }
        weak_free(chars);

        if (t->dims[0] < 0) {
            t->dims[0] = count;
        } else if (count == (uint64_t) t->dims[0] + 1) {
            ast_node_cleanup(vector_at(list, --list.count).value);
        } else if (count > (uint64_t) t->dims[0]) {
            weak_compile_error(start->line_no, start->col_no, "Initializer string is too long");
        }
    } else if (is(TOK_STRING_LITERAL) && type_is_char_array(t)) {
        /* char s[] = "...". */
        struct ast_node   *ast = parse_string_literal();
        struct ast_string *str = ast->ast;

        for (uint64_t i = 0; i <= str->len; ++i) {
            struct init_elem e = { .idx = i, .value = ast_char_init(str->value[i], ast->line_no, ast->col_no) };
            vector_push_back(list, e);
        }
        count = str->len + 1;
        ast_node_cleanup(ast);

        if (t->dims[0] < 0) {
            t->dims[0] = count;
        /* Terminating '\0' may not fit (C11, 6.7.9.14). */
        } else if (count == (uint64_t) t->dims[0] + 1) {
            ast_node_cleanup(vector_at(list, --list.count).value);
        } else if (count > (uint64_t) t->dims[0]) {
            weak_compile_error(start->line_no, start->col_no, "Initializer string is too long");
        }
    } else if (is_char('{')) {
        parse_array_init_list(&list, t, 0, 0, &count);
        if (t->dims[0] < 0) {
            uint64_t sub = elements_count(t, 1);
            t->dims[0] = (count + sub - 1) / sub;
        }
    } else {
        weak_compile_error(start->line_no, start->col_no, "Array initializer must be an initializer list");
    }

    if (braced) {
        end_braced_string();
    }

    *out = list;
}

static void parse_array_init(
    ast_array_t     *out,
    struct type     *t,
    struct token    *name,
    struct token   **dims_loc,
    uint32_t         line_no,
    uint32_t         col_no
) {
    struct token *start = peek_current();
    init_list_t   list  = {0};

    parse_array_init_values(t, &list);

    uint64_t total = elements_count(t, 0);

    /* Elements are converted as by assignment (C11, 6.7.9.11). */
    struct type elem = *t;
    elem.dims_count = 0;
    vector_foreach(list, i) {
        struct init_elem *e   = &vector_at(list, i);
        struct token      loc = { .line_no = e->value->line_no, .col_no = e->value->col_no };
        e->value = convert_to(e->value, &elem, &loc);
    }

    vector_push_back(*out, make_decl(t, name, NULL, dims_loc, line_no, col_no));

    /* Large or multidimensional array is zeroed as a whole, then
       initialized elements are stored. */
    if ((t->dims_count > 1 && total > parse_max_init_zero_unroll) || total > parse_max_init_stores ||
        (t->ptr_depth > 0 && list.count < total)) {
        struct token loc = *start;
        vector_push_back(*out, make_copy(char_ptr(sym(name->data, &loc), &loc), NULL, type_size(t, &loc), &loc));
        vector_foreach(list, i) {
            struct init_elem *e = &vector_at(list, i);
            vector_push_back(*out, make_elem_store(t, name->data, e->idx, e->value, e->value->line_no, e->value->col_no));
        }
        vector_free(list);
        return;
    }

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
    while (tail > 0 && !inited[tail - 1]) {
        --tail;
    }

    for (uint64_t i = 0; i < total; ++i) {
        if (inited[i]) {
            continue;
        }

        if (t->ptr_depth > 0) {
            parse_error_unsupported(start, "Implicitly zeroed pointer arrays");
        }

        if (t->dims_count == 1 && i == tail && total - tail > parse_max_init_zero_unroll) {
            vector_push_back(*out, make_zero_loop(t, name->data, tail, total, line_no, col_no));
            break;
        }

        vector_push_back(*out, make_elem_store(t, name->data, i, zero_of(t->dt, line_no, col_no), line_no, col_no));

        if (++stores > parse_max_init_stores) {
            weak_compile_error(start->line_no, start->col_no, "Array initializer is too large");
        }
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

    vector_foreach(*list, i) {
        if (vector_at(*list, i).idx + 1 > size) {
            size = vector_at(*list, i).idx + 1;
        }
    }

    struct ast_node **elems = weak_calloc(size ? size : 1, sizeof (struct ast_node *));

    vector_foreach(*list, i)
        elems[vector_at(*list, i).idx] = vector_at(*list, i).value;

    for (uint64_t i = 0; i < size; ++i) {
        if (!elems[i]) {
            elems[i] = zero_of(t->ptr_depth ? D_T_INT : t->dt, loc->line_no, loc->col_no);
        }
    }

    vector_free(*list);
    return ast_compound_init(size, elems, loc->line_no, loc->col_no);
}

static struct ast_node *parse_scalar_init();

/**********************************************
 **    Aggregate initializers and copies     **
 **********************************************/
static struct ast_node *object_address(struct ast_node *e, struct token *loc);
static struct ast_node *convert_to(struct ast_node *e, struct type *to, struct token *loc);
static bool             type_is_bool(struct type *t);
static bool             type_is_arith(struct type *t);
static bool             type_deref(struct type *t);
static void             type_decay(struct type *t);

/* Statements, which go before the statement being parsed,
   like declaration of compound literal. */
static ast_array_t pending;
/* Declarations, which go before the external declaration
   being parsed. */
static ast_array_t hoisted_protos;
/* Function being parsed returns structure of this type. */
static struct type cur_sret;
/* Counter of names of temporaries. */
static uint32_t    tmp_idx;

static bool type_is_aggregate(struct type *t)
{
    return t->dims_count > 0 || (t->ptr_depth == 0 && t->dt == D_T_STRUCT);
}

static bool type_is_struct_object(struct type *t)
{
    return t->ptr_depth == 0 && t->dims_count == 0 && t->dt == D_T_STRUCT;
}

/* Scalar, which is stored at offset of object, or structure,
   which is copied there. */
struct init_item {
    uint64_t         off;
    struct type      type;
    struct ast_node *value;
    bool             copy;
    /* Value is declaration of temporary, which next items refer
       to, see init_share_values(). Nothing is stored. */
    bool             decl;
};

typedef vector_t(struct init_item) init_items_t;

static void init_value(struct type *t, uint64_t off, init_items_t *items, struct ast_node *pre);

static struct ast_node *make_var(const char *name, struct type *t, struct ast_node *body, struct token *loc);

/* Values of overridden initializers. Nodes are known by address
   (see array_values), so they are freed after parsing. */
static ast_array_t overridden_values;

/* Number of sub-objects of aggregate, -1 for array of unknown size. */
static int64_t aggr_count(struct type *t, struct token *loc)
{
    if (t->dims_count > 0) {
        return t->dims[0];
    }

    struct tag *tag = tag_lookup(t->type_name);
    if (!tag || !tag->complete) {
        weak_compile_error(loc->line_no, loc->col_no, "Initialization of incomplete type");
    }
    return tag->is_union ? 1 : (int64_t) tag->members.count;
}

/* Type and offset of `k`'th sub-object. */
static void aggr_sub(struct type *t, uint64_t k, struct type *sub, uint64_t *off, struct token *loc)
{
    if (t->dims_count > 0) {
        *sub = *t;
        type_deref(sub);
        *off = k * (uint64_t) type_size(sub, loc);
        return;
    }

    struct member *m = &vector_at(tag_lookup(t->type_name)->members, k);
    *sub = m->type;
    *off = m->offset;
    /* Flexible array member takes size of its initializer (GNU). */
    if (sub->dims_count > 0 && sub->dims[0] == 0) {
        sub->dims[0] = -1;
    }
}

/* Size of object of type `t` with initialized flexible array member. */
static uint64_t init_extent(struct type *t, init_items_t *items, struct token *loc)
{
    uint64_t size = (uint64_t) type_size(t, loc);

    vector_foreach(*items, i) {
        struct init_item *it = &vector_at(*items, i);
        if (!it->decl) {
            uint64_t end = it->off + (uint64_t) type_size(&it->type, loc);
            size = end > size ? end : size;
        }
    }
    return size;
}

/* Object without static storage has size of its type. */
static void init_reject_flexible(struct type *t, init_items_t *items, struct token *loc)
{
    if (init_extent(t, items, loc) > (uint64_t) type_size(t, loc)) {
        weak_compile_error(loc->line_no, loc->col_no, "Initialization of flexible array member of automatic object");
    }
}

/* The last static initializer needs so many bytes, see init_extent(). */
static uint64_t static_init_size;

/* Declaration of structure is array of its bytes, it is extended to
   hold initializer of flexible array member. */
static void static_decl_extend(struct ast_node *decl, struct type *t)
{
    if (!type_is_struct_object(t) || decl->type != AST_ARRAY_DECL) {
        return;
    }
    struct ast_compound *arity = ((struct ast_array_decl *) decl->ast)->arity->ast;
    struct ast_int      *bytes = arity->stmts[0]->ast;
    if ((uint64_t) bytes->value < static_init_size) {
        bytes->value = (int64_t) static_init_size;
    }
}

static void init_push(init_items_t *items, uint64_t off, struct type *t, struct ast_node *value, bool copy)
{
    struct init_item it = { .off = off, .type = *t, .value = value, .copy = copy };
    vector_push_back(*items, it);
}

/* Array of characters initialized by string literal. */
static void init_string(struct type *t, uint64_t off, init_items_t *items, struct ast_node *ast)
{
    struct ast_string *str = ast->ast;
    uint64_t           len = str->len + 1;

    if (t->dims[0] < 0) {
        t->dims[0] = len;
    } else if (len > (uint64_t) t->dims[0] + 1) {
        weak_compile_error(ast->line_no, ast->col_no, "Initializer string is too long");
    }

    struct type ch = { .dt = t->dt };
    for (uint64_t i = 0; i < len && i < (uint64_t) t->dims[0]; ++i) {
        init_push(items, off + i, &ch, ast_char_init(str->value[i], ast->line_no, ast->col_no), 0);
    }
    ast_node_cleanup(ast);
}

/* Leaves of aggregate, taken one by one from enclosing list,
   since braces are omitted (C11, 6.7.9.20).

   \return Whether list has more elements. */
static bool init_elided(struct type *t, uint64_t off, init_items_t *items, struct ast_node **pre, bool *first)
{
    if (!type_is_aggregate(t)) {
        if (!*first) {
            if (!is_char(',') || tok_is(peek_ahead(1), '}')) {
                return 0;
            }
            require_char(',');
        }
        *first = 0;
        struct ast_node *value = *pre ? *pre : parse_assignment();
        *pre = NULL;
        init_push(items, off, t, value, 0);
        return 1;
    }

    if (type_is_char_array(t)) {
        if (!*pre && !*first && is_char(',') && peek_ahead(1)->type == TOK_STRING_LITERAL) {
            require_char(',');
            *pre   = parse_assignment();
            *first = 1;
        }
        if (*pre && (*pre)->type == AST_STRING) {
            init_string(t, off, items, *pre);
            *pre   = NULL;
            *first = 0;
            return 1;
        }
    }

    int64_t n = aggr_count(t, peek_current());
    for (int64_t k = 0; k < n; ++k) {
        struct type sub = {0};
        uint64_t    sub_off = 0;
        aggr_sub(t, k, &sub, &sub_off, peek_current());
        if (!init_elided(&sub, off + sub_off, items, pre, first)) {
            return 0;
        }
    }
    return 1;
}

/* Member or elements of array, which are initialized. */
struct designator {
    int64_t from;
    int64_t to; /* Inclusive, equal to `from` if not a range. */
};

/* Designator `.name`, `[index]` (C11, 6.7.9.6) or
   `[from ... to]` (GNU). */
static struct designator parse_designator(struct type *t, struct token *loc)
{
    struct designator d = {0};

    if (accept(TOK_DOT)) {
        struct token *name = require_token(TOK_SYMBOL);
        if (!type_is_struct_object(t)) {
            weak_compile_error(name->line_no, name->col_no, "Field designator for non-structure");
        }
        struct tag *tag = tag_lookup(t->type_name);
        vector_foreach(tag->members, i) {
            if (!strcmp(vector_at(tag->members, i).name, name->data)) {
                d.from = d.to = (int64_t) i;
                return d;
            }
        }
        weak_compile_error(name->line_no, name->col_no, "No member named `%s`", name->data);
    }

    require_char('[');
    if (t->dims_count == 0) {
        weak_compile_error(loc->line_no, loc->col_no, "Array designator for non-array");
    }

    d.from = d.to = parse_const_expr();
    if (accept(TOK_ELLIPSIS)) {
        d.to = parse_const_expr();
        if (d.to < d.from) {
            weak_compile_error(loc->line_no, loc->col_no, "Empty index range in initializer");
        }
    }
    require_char(']');

    if (d.from < 0 || (t->dims[0] >= 0 && d.to >= t->dims[0])) {
        weak_compile_error(loc->line_no, loc->col_no, "Designator index out of bounds");
    }
    return d;
}

/* Range designator: `count` sub-objects, `stride` bytes apart. */
struct init_range {
    uint64_t count;
    uint64_t stride;
};

typedef vector_t(struct init_range) init_ranges_t;

/* Sub-object of type `t` at `off`, repeated by ranges, is initialized
   again, so the last initializer is used (C11, 6.7.9.19). Items since
   `begin`, which are inside of it, are removed. */
static void init_override(
    init_items_t  *items,
    uint64_t       begin,
    struct type   *t,
    uint64_t       off,
    init_ranges_t *ranges,
    struct token  *loc
) {
    uint32_t width   = 0;
    uint32_t boff    = 0;
    bool     bits    = type_bitfield(t, &width, &boff);
    bool     unsized = t->dims_count > 0 && t->dims[0] < 0;
    uint64_t size    = unsized ? UINT64_MAX : (uint64_t) type_size(t, loc);
    uint64_t kept    = begin;

    for (uint64_t i = begin; i < items->count; ++i) {
        struct init_item *it     = &vector_at(*items, i);
        bool              inside = !it->decl && it->off >= off;

        if (inside) {
            uint64_t rel = it->off - off;
            vector_foreach(*ranges, j) {
                struct init_range *r   = &vector_at(*ranges, j);
                uint64_t           idx = r->stride ? rel / r->stride : 0;
                if (idx >= r->count) {
                    idx = r->count - 1;
                }
                rel -= idx * r->stride;
            }

            if (bits) {
                /* Other fields of the same unit are kept. */
                uint32_t w = 0;
                uint32_t o = 0;
                inside = rel == 0 && type_bitfield(&it->type, &w, &o) && o >= boff && o + w <= boff + width;
            } else {
                inside = rel < size && (uint64_t) type_size(&it->type, loc) <= size - rel;
            }
        }

        if (inside) {
            vector_push_back(overridden_values, it->value);
        } else {
            vector_at(*items, kept++) = *it;
        }
    }
    items->count = kept;
}

/* Value of range is evaluated once, so the one with side effects
   is computed to temporary. */
static void init_share_values(init_items_t *items, uint64_t begin, struct token *loc)
{
    init_items_t shared = {0};

    for (uint64_t i = begin; i < items->count; ++i) {
        struct init_item  it   = vector_at(*items, i);
        struct ast_node  *copy = it.decl ? NULL : ast_node_clone(it.value);

        if (it.decl || copy) {
            ast_node_cleanup(copy);
            vector_push_back(shared, it);
            continue;
        }

        char        name[64];
        struct type tmp   = it.type;
        uint32_t    width = 0;
        uint32_t    boff  = 0;

        snprintf(name, sizeof (name), "__range%u", ++tmp_idx);

        /* Bit-field has type of its unit. */
        if (type_bitfield(&it.type, &width, &boff)) {
            tmp.type_name = NULL;
        }

        struct ast_node *body = NULL;
        if (it.copy) {
            /* Address of structure. */
            struct type p = { .dt = D_T_CHAR, .ptr_depth = 1 };
            tmp  = p;
            body = object_address(it.value, loc);
        } else {
            body = convert_to(it.value, &tmp, loc);
        }

        struct init_item decl = { .value = make_var(name, &tmp, body, loc), .decl = 1 };
        vector_push_back(shared, decl);

        it.value = it.copy ? value_at(sym(name, loc), &it.type, loc) : sym(name, loc);
        vector_push_back(shared, it);
    }

    items->count = begin;
    vector_foreach(shared, i) {
        vector_push_back(*items, vector_at(shared, i));
    }
    vector_free(shared);
}

/* Items since `begin` initialize the first sub-object of each range,
   they are repeated for the rest. */
static void init_repeat(init_items_t *items, uint64_t begin, init_ranges_t *ranges, struct token *loc)
{
    if (ranges->count == 0) {
        return;
    }

    init_share_values(items, begin, loc);

    /* From the innermost range. */
    vector_foreach_back(*ranges, i) {
        struct init_range r   = vector_at(*ranges, i);
        uint64_t          end = items->count;

        for (uint64_t k = 1; k < r.count; ++k) {
            for (uint64_t j = begin; j < end; ++j) {
                struct init_item it = vector_at(*items, j);
                if (it.decl) {
                    continue;
                }
                it.off  += k * r.stride;
                it.value = ast_node_clone(it.value);
                vector_push_back(*items, it);
            }
        }
    }
}

/* Anonymous member of `t`, which starts at member `k`. */
static struct anon_group *anon_group_at(struct type *t, int64_t k)
{
    if (!type_is_struct_object(t)) {
        return NULL;
    }
    struct tag *tag = tag_lookup(t->type_name);
    if (!tag) {
        return NULL;
    }
    vector_foreach(tag->anons, i) {
        if ((int64_t) vector_at(tag->anons, i).first == k) {
            return &vector_at(tag->anons, i);
        }
    }
    return NULL;
}

/* Elements of braced list. \return Number of elements of array. */
static int64_t init_list(struct type *t, uint64_t off, init_items_t *items)
{
    struct token *start = require_char('{');
    int64_t       n     = aggr_count(t, start);
    int64_t       k     = 0;
    int64_t       max   = 0;
    uint64_t      begin = items->count;

    while (!is_char('}')) {
        struct token *loc    = peek_current();
        struct type   sub    = {0};
        uint64_t      sub_off = 0;

        init_ranges_t ranges = {0};

        struct anon_group *g = is_char('{') ? anon_group_at(t, k) : NULL;

        if (g) {
            /* `{ .a = 1, { .b = 2 } }`, braces of anonymous member. */
            struct type anon = { .dt = D_T_STRUCT, .type_name = (char *) g->tag };
            if (k < max) {
                init_override(items, begin, &anon, off + g->offset, &ranges, loc);
            }
            init_value(&anon, off + g->offset, items, NULL);
            k = (int64_t) (g->first + g->count) - 1;
        } else if (is_char('.') || is_char('[')) {
            struct type outer = *t;
            bool        first = 1;
            bool        again = 0;

            /* .a[1].b = x */
            do {
                struct designator d     = parse_designator(&outer, loc);
                uint64_t          d_off = 0;

                aggr_sub(&outer, d.from, &sub, &d_off, loc);
                sub_off += d_off;

                if (d.to > d.from) {
                    struct init_range r = {
                        .count  = (uint64_t) (d.to - d.from) + 1,
                        .stride = (uint64_t) type_size(&sub, loc)
                    };
                    vector_push_back(ranges, r);
                }
                if (first) {
                    again = d.from < max;
                    k     = d.to;
                    first = 0;
                }
                outer = sub;
            } while (is_char('.') || is_char('['));

            require_char('=');
            if (again) {
                init_override(items, begin, &sub, off + sub_off, &ranges, loc);
            }

            uint64_t from = items->count;
            init_value(&sub, off + sub_off, items, NULL);
            init_repeat(items, from, &ranges, loc);
            vector_free(ranges);
        } else {
            if (n >= 0 && k >= n) {
                weak_compile_error(loc->line_no, loc->col_no, "Excess elements in initializer");
            }
            aggr_sub(t, k, &sub, &sub_off, loc);
            if (k < max) {
                init_override(items, begin, &sub, off + sub_off, &ranges, loc);
            }

            if (type_is_aggregate(&sub) && !is_char('{') &&
                !(type_is_char_array(&sub) && is(TOK_STRING_LITERAL)) && !is_wide_init(&sub)) {
                /* Structure expression or omitted braces. */
                struct ast_node *e  = parse_assignment();
                struct type      et = {0};
                if (type_is_struct_object(&sub) && expr_type(e, &et) && type_is_struct_object(&et)) {
                    init_push(items, off + sub_off, &sub, e, 1);
                } else {
                    bool first = 1;
                    init_elided(&sub, off + sub_off, items, &e, &first);
                }
            } else {
                init_value(&sub, off + sub_off, items, NULL);
            }
        }

        ++k;
        max = k > max ? k : max;
        if (!accept(TOK_COMMA)) {
            break;
        }
    }

    require_char('}');
    return max;
}

/* Initializer of object of type `t` at `off`. Size of array of
   unknown size is set according to it. */
static void init_value(struct type *t, uint64_t off, init_items_t *items, struct ast_node *pre)
{
    if (!type_is_aggregate(t)) {
        struct ast_node *value = pre ? pre : parse_scalar_init();
        init_push(items, off, t, value, 0);
        return;
    }

    if (!pre && accept_braced_string(t)) {
        init_value(t, off, items, NULL);
        end_braced_string();
        return;
    }

    /* Elements of vector are listed as ones of array. */
    if (!pre && is_char('{') && type_is_vector(t)) {
        struct type elems = *vector_elements(t);
        (void) init_list(&elems, off, items);
        return;
    }

    if (!pre && is_char('{')) {
        int64_t count = init_list(t, off, items);
        if (t->dims_count > 0 && t->dims[0] < 0) {
            t->dims[0] = count;
        }
        return;
    }

    if (!pre && is_wide_init(t)) {
        struct token *start = peek_current();
        uint64_t     *chars = NULL;
        uint64_t      len   = parse_wide_chars(&chars);
        struct type   ch    = { .dt = t->dt };

        if (t->dims[0] < 0) {
            t->dims[0] = len;
        } else if (len > (uint64_t) t->dims[0] + 1) {
            weak_compile_error(start->line_no, start->col_no, "Initializer string is too long");
        }
        for (uint64_t i = 0; i < len && i < (uint64_t) t->dims[0]; ++i) {
            init_push(items, off + i * data_type_size[t->dt], &ch, ast_int_init(chars[i], start->line_no, start->col_no), 0);
        }
        weak_free(chars);
        return;
    }

    if (!pre && type_is_char_array(t) && is(TOK_STRING_LITERAL)) {
        init_string(t, off, items, parse_string_literal());
        return;
    }

    struct ast_node *e  = pre ? pre : parse_assignment();
    struct type      et = {0};

    if (type_is_struct_object(t) && expr_type(e, &et) && type_is_struct_object(&et)) {
        init_push(items, off, t, e, 1);
        return;
    }

    weak_compile_error(e->line_no, e->col_no, "Invalid initializer of aggregate");
}

static struct ast_node *make_var(const char *name, struct type *t, struct ast_node *body, struct token *loc)
{
    struct token n = *loc;
    n.data = (char *) name;
    return make_decl(t, &n, body, NULL, loc->line_no, loc->col_no);
}

static struct ast_node *sym(const char *name, struct token *loc)
{
    return ast_sym_init(strdup(name), loc->line_no, loc->col_no);
}

/* for (long i = 0; i < n; ++i) dst[i] = src or 0; */
static struct ast_node *make_long_loop(const char *dst, const char *src, uint64_t n, struct token *loc)
{
    char i[64];
    snprintf(i, sizeof (i), "__i%u", ++tmp_idx);

    struct ast_node **di = weak_calloc(1, sizeof (struct ast_node *));
    di[0] = sym(i, loc);
    struct ast_node *lhs = ast_array_access_init(strdup(dst), ast_compound_init(1, di, loc->line_no, loc->col_no), loc->line_no, loc->col_no);
    struct ast_node *rhs = NULL;

    if (src) {
        struct ast_node **si = weak_calloc(1, sizeof (struct ast_node *));
        si[0] = sym(i, loc);
        rhs = ast_array_access_init(strdup(src), ast_compound_init(1, si, loc->line_no, loc->col_no), loc->line_no, loc->col_no);
    } else {
        rhs = ast_int_init(0, loc->line_no, loc->col_no);
    }

    struct ast_node **body = weak_calloc(1, sizeof (struct ast_node *));
    body[0] = ast_binary_init(TOK_ASSIGN, lhs, rhs, loc->line_no, loc->col_no);

    struct type lt = { .dt = D_T_LONG };
    return ast_for_init(
        make_var(i, &lt, int_lit(0, loc), loc),
        ast_binary_init(TOK_LT, sym(i, loc), int_lit(n, loc), loc->line_no, loc->col_no),
        ast_unary_init(AST_PREFIX_UNARY, TOK_INC, sym(i, loc), loc->line_no, loc->col_no),
        ast_compound_init(1, body, loc->line_no, loc->col_no),
        loc->line_no,
        loc->col_no
    );
}

/* *(T *) (p + off) of `bytes` sized integer. */
static struct ast_node *chunk_at(const char *p, uint64_t off, uint64_t bytes, struct token *loc)
{
    struct type t = {
        .dt = bytes == 8 ? D_T_LONG
            : bytes == 4 ? D_T_INT
            : bytes == 2 ? D_T_SHORT
            :              D_T_CHAR };
    struct ast_node *addr = sym(p, loc);
    if (off) {
        addr = ast_binary_init(TOK_PLUS, addr, int_lit(off, loc), loc->line_no, loc->col_no);
    }
    return value_at(addr, &t, loc);
}

/* Bytes of object at `dst` are copied from `src` (or zeroed, if
   it is NULL). Both are (char *). */
static struct ast_node *make_copy(struct ast_node *dst, struct ast_node *src, uint64_t size, struct token *loc)
{
    ast_array_t stmts = {0};
    char        d[64];
    char        s[64];
    struct type cp = { .dt = D_T_CHAR, .ptr_depth = 1 };

    snprintf(d, sizeof (d), "__dst%u", ++tmp_idx);
    snprintf(s, sizeof (s), "__src%u", tmp_idx);

    vector_push_back(stmts, make_var(d, &cp, dst, loc));
    if (src)
        vector_push_back(stmts, make_var(s, &cp, src, loc));

    uint64_t off = 0;

    /* Large object is copied by loop of 8 byte words. */
    if (size > 128) {
        char        dl[64];
        char        sl[64];
        struct type lp = { .dt = D_T_LONG, .ptr_depth = 1 };

        snprintf(dl, sizeof (dl), "__dstl%u", tmp_idx);
        snprintf(sl, sizeof (sl), "__srcl%u", tmp_idx);
        vector_push_back(stmts, make_var(dl, &lp, cast_to_type(sym(d, loc), &lp, loc), loc));
        if (src) {
            vector_push_back(stmts, make_var(sl, &lp, cast_to_type(sym(s, loc), &lp, loc), loc));
        }
        vector_push_back(stmts, make_long_loop(dl, src ? sl : NULL, size / 8, loc));
        off = size / 8 * 8;
    }

    for (uint64_t chunk = 8; chunk > 0; chunk /= 2) {
        while (size - off >= chunk) {
            struct ast_node *value = src ? chunk_at(s, off, chunk, loc) : int_lit(0, loc);
            vector_push_back(stmts, ast_binary_init(TOK_ASSIGN, chunk_at(d, off, chunk, loc), value, loc->line_no, loc->col_no));
            off += chunk;
        }
    }

    return ast_compound_init(stmts.count, stmts.data, loc->line_no, loc->col_no);
}

/* Object `name` is zeroed, then initialized elements are stored. */
static struct ast_node *ulong_value(struct ast_node *e, struct token *loc)
{
    struct type ul = { .dt = D_T_ULONG };
    return cast_to_type(e, &ul, loc);
}

static struct ast_node *bin(enum token_type op, struct ast_node *l, struct ast_node *r, struct token *loc)
{
    return ast_binary_init(op, l, r, loc->line_no, loc->col_no);
}

static int64_t bitfield_mask(uint32_t width)
{
    return width >= 64 ? -1 : (int64_t) ((1ULL << width) - 1);
}

static void emit_local_init(ast_array_t *out, const char *name, struct type *t, init_items_t *items, struct token *loc)
{
    vector_push_back(*out, make_copy(char_ptr(sym(name, loc), loc), NULL, type_size(t, loc), loc));

    vector_foreach(*items, i) {
        struct init_item *it = &vector_at(*items, i);

        if (it->decl) {
            vector_push_back(*out, it->value);
            continue;
        }

        struct ast_node  *p  = char_ptr(sym(name, loc), loc);

        if (it->off)
            p = ast_binary_init(TOK_PLUS, p, int_lit(it->off, loc), loc->line_no, loc->col_no);

        uint32_t width = 0;
        uint32_t boff  = 0;

        if (it->copy) {
            vector_push_back(*out, make_copy(p, object_address(it->value, loc), type_size(&it->type, loc), loc));
        } else if (type_bitfield(&it->type, &width, &boff)) {
            /* Object is zeroed: *(T *) p = (T) (*(T *) p | (v & mask) << off). */
            struct type      unit = it->type;
            unit.type_name = NULL;
            struct ast_node *q    = char_ptr(sym(name, loc), loc);
            if (it->off)
                q = ast_binary_init(TOK_PLUS, q, int_lit(it->off, loc), loc->line_no, loc->col_no);
            struct ast_node *field = bin(TOK_SHL, bin(TOK_BIT_AND, ulong_value(it->value, loc),
                                         int_lit(bitfield_mask(width), loc), loc), int_lit(boff, loc), loc);
            struct ast_node *merged = cast_to_type(bin(TOK_BIT_OR, ulong_value(value_at(q, &unit, loc), loc), field, loc), &unit, loc);
            vector_push_back(*out, bin(TOK_ASSIGN, value_at(p, &unit, loc), merged, loc));
        } else {
            vector_push_back(*out, ast_binary_init(TOK_ASSIGN, value_at(p, &it->type, loc), it->value, loc->line_no, loc->col_no));
        }
    }
}

/* Initializer of object with static storage: list of
   `offset = (type) value`, see define_global(). */
static struct ast_node *make_static_entries(init_items_t *items, struct token *loc)
{
    ast_array_t entries = {0};

    /* Bit-fields of one storage unit are one constant. */
    vector_foreach(*items, i) {
        struct init_item *it    = &vector_at(*items, i);
        uint32_t          width = 0;
        uint32_t          boff  = 0;
        int64_t           v     = 0;

        if (!it->value || !type_bitfield(&it->type, &width, &boff)) {
            continue;
        }
        if (!const_eval(it->value, &v)) {
            weak_compile_error(it->value->line_no, it->value->col_no, "Initializer element is not constant");
        }

        uint64_t unit = ((uint64_t) v & (uint64_t) bitfield_mask(width)) << boff;
        ast_node_cleanup(it->value);
        it->value = NULL;

        /* Other fields of the unit. */
        for (uint64_t j = i + 1; j < items->count; ++j) {
            struct init_item *jt = &vector_at(*items, j);
            uint32_t          jw = 0;
            uint32_t          jo = 0;
            if (!jt->value || jt->off != it->off || !type_bitfield(&jt->type, &jw, &jo)) {
                continue;
            }
            if (!const_eval(jt->value, &v)) {
                weak_compile_error(jt->value->line_no, jt->value->col_no, "Initializer element is not constant");
            }
            unit |= ((uint64_t) v & (uint64_t) bitfield_mask(jw)) << jo;
            ast_node_cleanup(jt->value);
            jt->value = NULL;
        }

        struct type t = it->type;
        t.type_name = NULL;
        vector_push_back(entries, ast_binary_init(
            TOK_ASSIGN,
            int_lit(it->off, loc),
            cast_to_type(int_lit((int64_t) unit, loc), &t, loc),
            loc->line_no,
            loc->col_no
        ));
    }

    vector_foreach(*items, i) {
        struct init_item *it = &vector_at(*items, i);

        /* Bit-field, which is merged above. */
        if (!it->value) {
            continue;
        }

        if (it->copy || it->decl) {
            weak_compile_error(it->value->line_no, it->value->col_no, "Initializer element is not constant");
        }

        vector_push_back(entries, ast_binary_init(
            TOK_ASSIGN,
            int_lit(it->off, loc),
            cast_to_type(it->value, &it->type, loc),
            loc->line_no,
            loc->col_no
        ));
    }

    return ast_compound_init(entries.count, entries.data, loc->line_no, loc->col_no);
}

/* Whether initializer of array of scalars is a plain list,
   which is lowered to element stores, see parse_array_init(). */
static bool is_plain_array_init(struct type *t)
{
    if (t->dims_count == 0 || t->dt == D_T_STRUCT) {
        return 0;
    }
    if (!is_char('{')) {
        return 1;
    }

    /* Designators anywhere in the list. */
    uint32_t depth = 0;
    for (uint32_t i = 0; ; ++i) {
        struct token *tok = peek_ahead(i);
        if (tok->type == TOK_EOF) {
            return 1;
        }
        /* Strings initialize rows, not elements. */
        if (tok->type == TOK_STRING_LITERAL && t->dims_count > 1 && t->ptr_depth == 0) {
            return 0;
        }
        if (tok_is(tok, '{')) {
            ++depth;
        }
        if (tok_is(tok, '}') && --depth == 0) {
            return 1;
        }
        if ((tok_is(tok, '{') || tok_is(tok, ',')) && (tok_is(peek_ahead(i + 1), '.') || tok_is(peek_ahead(i + 1), '['))) {
            return 0;
        }
    }
}



static void set_storage(struct ast_node *decl, enum ast_storage_class storage)
{
    if (decl->type == AST_VAR_DECL) {
        ((struct ast_var_decl *) decl->ast)->storage = storage;
    } else {
        ((struct ast_array_decl *) decl->ast)->storage = storage;
    }
}

/* `_Thread_local` or `__thread` object: each thread has own copy. */
static void set_thread_local(struct ast_node *decl, bool thread_local)
{
    if (decl->type == AST_VAR_DECL) {
        ((struct ast_var_decl *) decl->ast)->is_thread_local = thread_local;
    } else if (decl->type == AST_ARRAY_DECL) {
        ((struct ast_array_decl *) decl->ast)->is_thread_local = thread_local;
    }
}

/* Initializer of object with static storage, which follows `=`. */
static struct ast_node *parse_static_init(struct type *t)
{
    static_init_size = 0;

    struct token *loc = peek_current();

    if (type_is_aggregate(t) && is_plain_array_init(t)) {
        init_list_t list = {0};
        parse_array_init_values(t, &list);
        return make_static_array_body(t, &list, loc);
    }
    if (type_is_aggregate(t)) {
        init_items_t items = {0};
        init_value(t, 0, &items, NULL);
        static_init_size = init_extent(t, &items, loc);
        struct ast_node *body = make_static_entries(&items, loc);
        vector_free(items);
        return body;
    }
    return parse_scalar_init();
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

    if (t->dt == D_T_VOID && t->ptr_depth == 0) {
        weak_compile_error(d->name->line_no, d->name->col_no, "Variable `%s` has incomplete type `void`", d->name->data);
    }

    if (accept(TOK_ASSIGN)) {
        if (storage == AST_STORAGE_EXTERN && !file_scope) {
            weak_compile_error(d->name->line_no, d->name->col_no, "Block scope extern declaration with initializer");
        }
        /* extern int x = 1; is a definition. */
        if (storage == AST_STORAGE_EXTERN) {
            storage = AST_STORAGE_GLOBAL;
        }

        body = parse_static_init(t);
    }

    /* Declaration of array of unknown size, defined elsewhere. */
    bool unsized = t->dims_count > 0 && t->dims[0] < 0;
    if (unsized) {
        if (storage != AST_STORAGE_EXTERN)
            weak_compile_error(d->name->line_no, d->name->col_no, "Array `%s` has unknown size", d->name->data);
        t->dims[0] = 1;
    }

    if (storage != AST_STORAGE_EXTERN && type_is_incomplete_struct(t)) {
        /* Reports the error. */
        (void) type_size(t, d->name);
    }

    struct ast_node *decl = make_decl(t, d->name, body, d->dims_loc, spec->line_no, spec->col_no);
    if (body) {
        static_decl_extend(decl, t);
    }
    set_storage(decl, storage);
    if (unsized && decl->type == AST_ARRAY_DECL) {
        ((struct ast_array_decl *) decl->ast)->unsized = 1;
    }

    struct sym_attr attr = spec->sym;
    sym_attr_merge(&attr, &d->sym);
    if (storage != AST_STORAGE_EXTERN) {
        uint64_t size = 0;
        type_layout(t, d->name, &size, &attr.type_align);
        if (attr.type_align == 0) {
            attr.type_align = 1;
        }
    }
    if (file_scope || storage == AST_STORAGE_EXTERN) {
        sym_attr_put(d->name->data, &attr);
    } else {
        /* Name of symbol is given by IR generator. */
        decl->sym_attr  = weak_calloc(1, sizeof (struct sym_attr));
        *decl->sym_attr = attr;
    }
    return decl;
}

/* Initializer of scalar: `= expr` or `= { expr }`. */
static struct ast_node *parse_scalar_init()
{
    if (!is_char('{')) {
        return parse_assignment();
    }

    struct token    *start = require_char('{');
    struct ast_node *value = parse_assignment();

    accept(TOK_COMMA);
    if (!is_char('}')) {
        weak_compile_error(start->line_no, start->col_no, "Excess elements in scalar initializer");
    }
    require_char('}');

    return value;
}



/**********************************************
 **         Local declarations               **
 **********************************************/
static struct tag *struct_tag_of(struct type *t, struct token *loc);
static struct ast_node *address_of(struct ast_node *operand, struct token *t);
static struct ast_node *call_of(const char *name, ast_array_t *args, struct token *loc);
static const char      *fn_asm_name(const char *name);
static struct ast_node *make_binary(enum token_type op, struct ast_node *l, struct ast_node *r, struct token *loc);

/* Objects declared with __attribute__ ((cleanup (fn))) (GNU).
   Declaration is followed by hidden pointer to the object

     T x __attribute__ ((cleanup (fn))) = ...;
     void *__cleanupN = &x;

   and `fn(__cleanupN)` is called where control leaves scope of
   the object: at the end of block, before `return`, `break`,
   `continue` and `goto`. The object itself may be hidden by
   declaration of inner scope there. */
struct cleanup {
    const char *fn;
    uint32_t    idx;
};

typedef vector_t(struct cleanup) cleanups_t;

/* Objects of scopes being parsed, the last one is innermost. */
static cleanups_t         cleanups;
static uint32_t           cleanup_idx;
/* Count of `cleanups` outside of statements, which `break` and
   `continue` exit. */
static vector_t(uint64_t) break_marks;
static vector_t(uint64_t) continue_marks;

/* `goto` or label with objects, which are alive there. */
struct jump {
    const char      *label;
    /** Compound of `goto`, calls are added to it. */
    struct ast_node *node;
    struct token    *loc;
    cleanups_t       alive;
};

typedef vector_t(struct jump) jumps_t;

static jumps_t goto_jumps;
static jumps_t label_jumps;

static void cleanup_call(ast_array_t *out, struct cleanup *c, struct token *loc)
{
    ast_array_t      args     = {0};
    const char      *asm_name = fn_asm_name(c->fn);
    char             name[64];

    snprintf(name, sizeof (name), "__cleanup%u", c->idx);
    vector_push_back(args, sym(name, loc));

    struct ast_node *call = call_of(asm_name ? asm_name : c->fn, &args, loc);
    call->void_cast = 1;
    vector_push_back(*out, call);
}

/* Calls for objects declared after `mark`, in reverse order. */
static void cleanup_calls(ast_array_t *out, uint64_t mark, struct token *loc)
{
    for (uint64_t i = cleanups.count; i > mark; --i) {
        cleanup_call(out, &vector_at(cleanups, i - 1), loc);
    }
}

/* Whether control does not go to the end of `n`. */
static bool is_jump(struct ast_node *n)
{
    switch (n->type) {
    case AST_RETURN_STMT:
    case AST_BREAK_STMT:
    case AST_CONTINUE_STMT:
    case AST_GOTO_STMT:
        return 1;
    case AST_COMPOUND_STMT: {
        struct ast_compound *c = n->ast;
        return !c->is_comma && c->size > 0 && is_jump(c->stmts[c->size - 1]);
    }
    default:
        return 0;
    }
}

/* End of block, which started with `mark` objects. */
static void cleanup_scope_end(ast_array_t *out, uint64_t mark, struct token *loc)
{
    if (cleanups.count > mark && !(out->count > 0 && is_jump(vector_back(*out)))) {
        cleanup_calls(out, mark, loc);
    }
    cleanups.count = mark;
}

static void cleanup_register(ast_array_t *out, const char *fn, struct token *name)
{
    struct cleanup   c   = { .fn = fn, .idx = ++cleanup_idx };
    struct type      ptr = { .dt = D_T_VOID, .ptr_depth = 1 };
    struct token     loc = *name;
    char             ptr_name[64];
    struct ast_node *decl = NULL;

    snprintf(ptr_name, sizeof (ptr_name), "__cleanup%u", c.idx);
    loc.data = ptr_name;

    decl = make_decl(&ptr, &loc, cast_to_type(address_of(sym(name->data, name), name), &ptr, name),
                     NULL, name->line_no, name->col_no);
    decl->attr_unused = 1;
    vector_push_back(*out, decl);
    ident_put_typed(ptr_name, IDENT_OBJECT, &ptr);
    vector_push_back(cleanups, c);
}

static void jump_put(jumps_t *to, const char *label, struct ast_node *node, struct token *loc)
{
    struct jump j = { .label = label, .node = node, .loc = loc };
    vector_foreach(cleanups, i) {
        vector_push_back(j.alive, vector_at(cleanups, i));
    }
    vector_push_back(*to, j);
}

static void jumps_free(jumps_t *jumps)
{
    vector_foreach(*jumps, i) {
        vector_free(vector_at(*jumps, i).alive);
    }
    vector_clear(*jumps);
}

/* All labels of function are known: objects, which are not
   alive at the label, are cleaned before `goto`. */
static void cleanup_gotos()
{
    vector_foreach(goto_jumps, i) {
        struct jump *g = &vector_at(goto_jumps, i);
        struct jump *l = NULL;
        ast_array_t  stmts = {0};

        vector_foreach(label_jumps, j) {
            if (!strcmp(vector_at(label_jumps, j).label, g->label)) {
                l = &vector_at(label_jumps, j);
            }
        }
        if (!g->node || !l) {
            continue;
        }

        for (uint64_t k = g->alive.count; k > 0; --k) {
            struct cleanup *c     = &vector_at(g->alive, k - 1);
            bool            alive = 0;
            vector_foreach(l->alive, j) {
                alive |= vector_at(l->alive, j).idx == c->idx;
            }
            if (!alive) {
                cleanup_call(&stmts, c, g->loc);
            }
        }

        struct ast_compound *body = g->node->ast;
        for (uint64_t k = 0; k < body->size; ++k) {
            vector_push_back(stmts, body->stmts[k]);
        }
        weak_free(body->stmts);
        body->stmts = stmts.data;
        body->size  = stmts.count;
    }
    jumps_free(&goto_jumps);
    jumps_free(&label_jumps);
}

/* Variable length array (C11, 6.7.6.2) is allocated by function
   of prelude and freed at the end of its scope:

     unsigned long __vlaN = n * sizeof (T);
     T *a = __fcc_vla_alloc(__vlaN); */
static void parse_vla(ast_array_t *out, struct declarator *d, struct type *t)
{
    struct type      elem = *t;
    struct type      size = { .dt = D_T_ULONG };
    struct type      ptr  = {0};
    struct token     loc  = *d->name;
    uint32_t         idx  = ++tmp_idx;
    char             name[64];
    ast_array_t      args = {0};

    if (!ident_lookup(VLA_ALLOC_FN)) {
        parse_error_unsupported(d->name, "Variable length arrays without prelude");
    }
    if (is(TOK_ASSIGN)) {
        weak_compile_error(d->name->line_no, d->name->col_no,
            "Variable length array `%s` cannot be initialized", d->name->data);
    }

    type_deref(&elem);
    if (elem.dims_count > 0) {
        row_type_make(&ptr, &elem);
    } else {
        type_copy(&ptr, &elem);
        ++ptr.ptr_depth;
    }

    snprintf(name, sizeof (name), "__vla%u", idx);
    loc.data = name;
    struct ast_node *bytes = make_binary(TOK_STAR,
        cast_to_type(d->vla, &size, d->name),
        cast_to_type(int_lit(type_size(&elem, d->name), d->name), &size, d->name), d->name);
    struct ast_node *decl = make_decl(&size, &loc, bytes, NULL, d->name->line_no, d->name->col_no);
    decl->attr_unused = 1;
    vector_push_back(*out, decl);
    ident_put_typed(name, IDENT_OBJECT, &size);

    vector_push_back(args, sym(name, d->name));
    vector_push_back(*out, make_decl(&ptr, d->name,
        cast_to_type(call_of(VLA_ALLOC_FN, &args, d->name), &ptr, d->name),
        NULL, d->name->line_no, d->name->col_no));
    ident_put_typed(d->name->data, IDENT_OBJECT, &ptr);
    ident_lookup(d->name->data)->vla_idx = idx;
    type_free(&ptr);

    cleanup_register(out, VLA_FREE_FN, d->name);
}

/* GNU transparent union, like glibc's `__SOCKADDR_ARG` of bind():

     typedef union { struct sockaddr *a; ... } T __attribute__ ((transparent_union));

   Argument of such union type is any of its members, and union is
   passed as its first member (GCC), so type is the first member. */
static void transparent_union(struct type *t, uint32_t attrs, struct token *loc)
{
    if (!(attrs & ATTR_TRANSPARENT_UNION) || t->dt != D_T_STRUCT ||
        t->ptr_depth > 0 || t->dims_count > 0) {
        return;
    }

    struct tag *tag = struct_tag_of(t, loc);
    if (!tag->is_union || tag->members.count == 0) {
        return;
    }

    struct type first = {0};
    type_copy(&first, &vector_at(tag->members, 0).type);
    type_free(t);
    *t = first;
}

/* Large local aggregate with constant initializer is copied from
   hidden static object with the same initializer, like

     struct sock_filter f[] = { BPF_STMT(...), ... };

   Otherwise each element is stored by its own code, which makes
   huge function and stack frame. */
static bool emit_local_init_copy(ast_array_t *out, struct token *name, struct type *t, init_items_t *items)
{
    int32_t size = type_size(t, name);
    if (size < 64) {
        return 0;
    }

    vector_foreach(*items, i) {
        struct init_item *it = &vector_at(*items, i);
        int64_t           v  = 0;
        if (it->copy || it->decl || !it->value || !const_eval(it->value, &v)) {
            return 0;
        }
    }

    char         tmp[64];
    struct token loc = *name;
    snprintf(tmp, sizeof (tmp), "__init%u", ++tmp_idx);
    loc.data = tmp;

    struct ast_node *init = make_decl(t, &loc, make_static_entries(items, name), NULL, name->line_no, name->col_no);
    set_storage(init, AST_STORAGE_STATIC);
    /* Read by the copy below. */
    init->attr_unused = 1;
    vector_push_back(*out, init);
    ident_put_typed(tmp, IDENT_OBJECT, t);

    vector_push_back(*out, make_copy(
        char_ptr(sym(name->data, name), name),
        char_ptr(sym(tmp, name), name),
        (uint64_t) size,
        name
    ));
    return 1;
}

/* Declaration inside function (C11, 6.7). Each declarator
   becomes separate statement. */
/* typedef int T __attribute__ ((aligned (N))); */
static void typedef_align(struct type *t, struct decl_spec *spec, struct declarator *d)
{
    uint64_t align = d->sym.align > spec->sym.align ? d->sym.align : spec->sym.align;

    if (align > 0) {
        t->align = (uint32_t) align;
    }
}

static bool declare_fn(ast_array_t *out, struct decl_spec *spec, struct declarator *d, struct type *t, bool first);

/* Prototypes, which go before the function being parsed: functions
   of asm statements (see asm.h) and ones declared in blocks. */

/* `__auto_type x = init;` (GNU). Unlike other declarations, name
   is visible only after initializer. */
static void parse_auto_type_decl(ast_array_t *out, struct decl_spec *spec, struct token *spec_cleanup)
{
    if (spec->is_typedef || spec->is_static || spec->is_extern || spec->is_thread_local) {
        parse_error_unsupported(peek_current(), "`__auto_type` with storage class");
    }

    do {
        struct type   t    = {0};
        struct token *name = require_token(TOK_SYMBOL);

        attr_cleanup = NULL;
        uint32_t      attrs   = spec->attrs | skip_gnu_attributes();
        struct token *cleanup = attr_cleanup ? attr_cleanup : spec_cleanup;

        require_char('=');
        struct ast_node *init = parse_assignment();
        if (!expr_type(init, &t)) {
            weak_compile_error(name->line_no, name->col_no, "Cannot deduce type of `%s`", name->data);
        }
        type_decay(&t);
        /* Name is borrowed by expr_type(). */
        t.type_name = t.type_name ? strdup(t.type_name) : NULL;
        if (t.dims_count > 0 || (t.dt == D_T_VOID && t.ptr_depth == 0)) {
            parse_error_unsupported(name, "`__auto_type` of this kind");
        }

        cur_unused = (attrs & ATTR_UNUSED) != 0;
        ident_put_typed(name->data, IDENT_OBJECT, &t);
        if (type_is_struct_object(&t)) {
            init_items_t items = {0};
            init_value(&t, 0, &items, init);
            vector_push_back(*out, make_decl(&t, name, NULL, NULL, spec->line_no, spec->col_no));
            emit_local_init(out, name->data, &t, &items, name);
            vector_free(items);
        } else {
            vector_push_back(*out, make_decl(&t, name, convert_to(init, &t, name), NULL, spec->line_no, spec->col_no));
        }
        if (cleanup) {
            cleanup_register(out, cleanup->data, name);
        }
        type_free(&t);
    } while (accept(TOK_COMMA));

    cur_unused = 0;
    require_char(';');
}

static void parse_local_decl(ast_array_t *out)
{
    struct decl_spec spec = {0};

    attr_cleanup = NULL;
    parse_decl_spec(&spec);
    struct token *spec_cleanup = attr_cleanup;

    if (spec.struct_decl) {
        vector_push_back(*out, spec.struct_decl);
        spec.struct_decl = NULL;
    }

    if (accept(TOK_SEMICOLON)) {
        decl_spec_free(&spec);
        return;
    }

    if (spec.is_auto_type) {
        parse_auto_type_decl(out, &spec, spec_cleanup);
        decl_spec_free(&spec);
        return;
    }

    do {
        struct declarator d = {0};
        struct type       t = {0};

        attr_cleanup = NULL;
        parse_declarator(&d, /*abstract=*/0);
        struct token *cleanup = attr_cleanup ? attr_cleanup : spec_cleanup;
        cur_unused = ((spec.attrs | d.attrs) & ATTR_UNUSED) != 0;
        type_of(&t, &spec, &d);

        if (d.vla && (spec.is_typedef || spec.is_static || spec.is_extern)) {
            parse_error_unsupported(d.name, "Variable length arrays of this kind");
        }

        if (spec.is_typedef && d.is_fn) {
            /* `typedef int fn(int);` */
            struct type fn = {0};
            fn_type_make(&fn, &t, fn_signature(d.param_types, d.param_count));
            ident_put_typed(d.name->data, IDENT_TYPEDEF, &fn);
            struct ident *fn_type = ident_lookup(d.name->data);
            fn_type->params       = d.param_types;
            fn_type->params_count = d.param_count;
            fn_type->is_variadic  = d.variadic;
            d.param_types = NULL;
            d.param_count = 0;
            type_free(&fn);
            type_free(&t);
            declarator_free_params(&d);
            continue;
        }

        if (spec.is_typedef) {
            transparent_union(&t, spec.attrs | d.attrs, d.name);
            typedef_align(&t, &spec, &d);
            ident_put_typed(d.name->data, IDENT_TYPEDEF, &t);
            type_free(&t);
            continue;
        }

        if (d.is_fn && is_char('{')) {
            parse_error_unsupported(d.name, "Nested functions");
        }
        if (d.is_fn && spec.is_static) {
            weak_compile_error(d.name->line_no, d.name->col_no,
                "Function `%s` cannot be static at block scope", d.name->data);
        }
        /* Declaration goes before the function being parsed, its
           name is visible only in the block. */
        if (d.is_fn) {
            (void) declare_fn(&hoisted_protos, &spec, &d, &t, /*first=*/0);
            continue;
        }
        if (spec.is_thread_local && !spec.is_static && !spec.is_extern) {
            weak_compile_error(d.name->line_no, d.name->col_no,
                "Thread-local variable `%s` at block scope must be static or extern", d.name->data);
        }

        if (spec.is_static || spec.is_extern) {
            ident_put_typed(d.name->data, IDENT_OBJECT, &t);
            vector_push_back(*out, parse_static_object(
                &spec, &d, &t,
                spec.is_static ? AST_STORAGE_STATIC : AST_STORAGE_EXTERN,
                /*file_scope=*/0
            ));
            set_thread_local(vector_back(*out), spec.is_thread_local);
            struct ident *id = ident_lookup(d.name->data);
            type_free(&id->type);
            type_copy(&id->type, &t);
            type_free(&t);
            continue;
        }
        if (t.dt == D_T_VOID && t.ptr_depth == 0)
            weak_compile_error(d.name->line_no, d.name->col_no, "Variable `%s` has incomplete type `void`", d.name->data);

        if (d.vla) {
            parse_vla(out, &d, &t);
            type_free(&t);
            continue;
        }

        ident_put_typed(d.name->data, IDENT_OBJECT, &t);

        if (type_is_aggregate(&t) && accept(TOK_ASSIGN)) {
            if (is_plain_array_init(&t)) {
                parse_array_init(out, &t, d.name, d.dims_loc, spec.line_no, spec.col_no);
            } else {
                init_items_t items = {0};
                init_value(&t, 0, &items, NULL);
                init_reject_flexible(&t, &items, d.name);
                vector_push_back(*out, make_decl(&t, d.name, NULL, d.dims_loc, spec.line_no, spec.col_no));
                if (!emit_local_init_copy(out, d.name, &t, &items)) {
                    emit_local_init(out, d.name->data, &t, &items, d.name);
                }
                vector_free(items);
            }
            /* Size could be derived from initializer. */
            struct ident *id = ident_lookup(d.name->data);
            type_free(&id->type);
            type_copy(&id->type, &t);
        } else if (t.dims_count > 0) {
            if (t.dims[0] < 0)
                weak_compile_error(d.name->line_no, d.name->col_no, "Array `%s` has unknown size", d.name->data);
            vector_push_back(*out, make_decl(&t, d.name, NULL, d.dims_loc, spec.line_no, spec.col_no));
        } else {
            struct ast_node *body = NULL;

            if (accept(TOK_ASSIGN)) {
                body = parse_scalar_init();
            }
            if (body) {
                body = convert_to(body, &t, d.name);
            }

            vector_push_back(*out, make_decl(&t, d.name, body, NULL, spec.line_no, spec.col_no));
        }

        if (cleanup) {
            cleanup_register(out, cleanup->data, d.name);
        }

        type_free(&t);
    } while (accept(TOK_COMMA));

    cur_unused = 0;
    require_char(';');
    decl_spec_free(&spec);
}



/**********************************************
 **              Expressions                 **
 **********************************************/
/* Expression without comma operator. */
static struct ast_node *parse_expr()
{
    struct ast_node *expr = parse_assignment();

    if (!is_char(',')) {
        return expr;
    }

    /* Comma operator (C11, 6.5.17). */
    ast_array_t list = {0};
    vector_push_back(list, expr);
    while (accept(TOK_COMMA)) {
        vector_push_back(list, parse_assignment());
    }

    struct ast_node *comma = ast_compound_init(list.count, list.data, expr->line_no, expr->col_no);
    ((struct ast_compound *) comma->ast)->is_comma = 1;
    return comma;
}

/* Comma separated expressions, whose values are discarded:
   expression statement, for loop initializer and increment. */
static void parse_expr_list(ast_array_t *out)
{
    do {
        vector_push_back(*out, parse_assignment());
    } while (accept(TOK_COMMA));
}

static struct ast_node *object_address(struct ast_node *e, struct token *loc);
static struct ast_node *value_at(struct ast_node *p, struct type *t, struct token *loc);

static struct ast_node *make_cast(struct type *t, struct ast_node *operand, struct token *loc)
{
    struct type from = {0};

    /* Vector is converted to type of the same size, its bytes are
       not changed (GNU). */
    if (expr_type(operand, &from) && type_is_vector(&from) && !(t->dt == D_T_VOID && t->ptr_depth == 0)) {
        if (type_size(t, loc) != type_size(&from, loc)) {
            weak_compile_error(loc->line_no, loc->col_no, "Cast of vector to type of different size");
        }
        return value_at(object_address(operand, loc), t, loc);
    }

    if (t->ptr_depth > 0) {
        struct ast_node          *cast = ast_implicit_cast_init(t->dt, operand, loc->line_no, loc->col_no);
        struct ast_implicit_cast *c    = cast->ast;
        c->ptr_depth = t->ptr_depth + (t->dims_count > 0 ? 1 : 0);
        c->type_name = t->type_name ? strdup(t->type_name) : NULL;
        return cast;
    }

    switch (t->dt) {
    case D_T_VOID:
        /* (void) expr. Value is just discarded, but it is not
           reported as unused. */
        operand->void_cast = 1;
        return operand;
    case D_T_STRUCT:
        weak_compile_error(loc->line_no, loc->col_no, "Cast to structure type");
    default:
        return ast_implicit_cast_init(t->dt, operand, loc->line_no, loc->col_no);
    }
}

/* Type of object pointed by pointer or element of array. */
static bool type_deref(struct type *t)
{
    if (type_is_row(t)) {
        row_type_deref(t);
        return 1;
    }
    if (t->dims_count > 0) {
        memmove(t->dims, t->dims + 1, --t->dims_count * sizeof (int32_t));
        return 1;
    }
    if (t->ptr_depth > 0) {
        --t->ptr_depth;
        return 1;
    }
    return 0;
}

/* Value of array is pointer to its first element. */
/* Pointer to `array`, name of type is freed after parsing. */
static void type_address_of_array(struct type *t)
{
    struct type array = *t;
    row_type_make(t, &array);
    vector_push_back(borrowed_names, t->type_name);
}

static void type_decay(struct type *t)
{
    /* Multidimensional array is converted to pointer to its row. */
    if (t->dims_count > 1) {
        type_deref(t);
        type_address_of_array(t);
        return;
    }
    if (t->dims_count > 0) {
        type_deref(t);
        ++t->ptr_depth;
    }
}

static bool type_is_pointer(struct type *t)
{
    return t->ptr_depth > 0 || t->dims_count > 0;
}

/* Type of expression. Structure name of result is borrowed
   from declarations, it must not be freed. */
/* Integer promotion (C11, 6.3.1.1): types smaller than `int`
   are computed as `int`. */
static void type_promote(struct type *t)
{
    if (t->ptr_depth == 0 && t->dims_count == 0 && !data_type_is_float(t->dt) &&
        (data_type_is_integral(t->dt) || t->dt == D_T_BOOL) &&
        data_type_size[t->dt] < data_type_size[D_T_INT]) {
        t->dt = D_T_INT;
    }
}

/* `double` is above `float`, which is above integer types
   in usual arithmetic conversions (C11, 6.3.1.8). */
static int float_rank(enum data_type dt)
{
    return dt == D_T_DOUBLE ? 2 : dt == D_T_FLOAT ? 1 : 0;
}

static bool expr_type(struct ast_node *ast, struct type *out)
{
    memset(out, 0, sizeof (*out));

    switch (ast->type) {
    case AST_INT:   out->dt = D_T_INT;   return 1;
    case AST_CHAR:  out->dt = D_T_INT;   return 1; /* Character constant is int. */
    case AST_FLOAT: out->dt = D_T_DOUBLE; return 1;
    case AST_BOOL:  out->dt = D_T_BOOL;  return 1;
    case AST_STRING:
        out->dt = D_T_CHAR;
        out->dims_count = 1;
        out->dims[0] = ((struct ast_string *) ast->ast)->len + 1;
        return 1;
    case AST_SYMBOL: {
        struct ident *id = ident_lookup(((struct ast_sym *) ast->ast)->value);
        if (!id || (id->kind != IDENT_OBJECT && id->kind != IDENT_FUNCTION)) {
            return 0;
        }
        *out = id->type;
        return 1;
    }
    case AST_ARRAY_ACCESS: {
        struct ast_array_access *access = ast->ast;
        struct ast_compound     *idxs   = access->indices->ast;
        struct ident            *id     = ident_lookup(access->name);
        if (!id || id->kind != IDENT_OBJECT) {
            return 0;
        }
        *out = id->type;
        for (uint64_t i = 0; i < idxs->size; ++i) {
            if (!type_deref(out)) {
                return 0;
            }
        }
        return 1;
    }
    case AST_IMPLICIT_CAST: {
        struct ast_implicit_cast *cast = ast->ast;
        out->dt = cast->to;
        out->ptr_depth = cast->ptr_depth;
        out->type_name = cast->type_name;
        return 1;
    }
    case AST_FUNCTION_CALL: {
        struct ast_fn_call *call = ast->ast;
        /* Structure name is given by cast of the call. */
        if (call->callee) {
            out->dt        = call->ret_dt;
            out->ptr_depth = call->ret_ptr_depth;
            return 1;
        }
        struct ident *id = ident_lookup_fn(call->name);
        if (!id || id->kind != IDENT_FUNCTION) {
            return 0;
        }
        *out = id->type;
        return 1;
    }
    case AST_PREFIX_UNARY:
    case AST_POSTFIX_UNARY: {
        struct ast_unary *unary = ast->ast;
        if (!expr_type(unary->operand, out)) {
            return 0;
        }
        switch (unary->op) {
        case TOK_STAR:
            return type_deref(out);
        case TOK_BIT_AND:
            if (out->dims_count > 0) {
                type_address_of_array(out);
                return 1;
            }
            ++out->ptr_depth;
            return 1;
        case TOK_NOT:
            memset(out, 0, sizeof (*out));
            out->dt = D_T_INT;
            return 1;
        case TOK_MINUS:
        case TOK_TILDE: /* Fall through. */
            type_promote(out);
            return 1;
        default:
            return 1;
        }
    }
    case AST_CONDITIONAL:
        return expr_type(((struct ast_conditional *) ast->ast)->lhs, out);
    case AST_COMPOUND_STMT: {
        struct ast_compound *comma = ast->ast;
        if (!comma->is_comma || comma->size == 0) {
            return 0;
        }
        return expr_type(comma->stmts[comma->size - 1], out);
    }
    case AST_BINARY: {
        struct ast_binary *bin = ast->ast;
        struct type        l   = {0};
        struct type        r   = {0};
        switch (bin->op) {
        case TOK_LT:
        case TOK_GT:
        case TOK_LE:
        case TOK_GE:
        case TOK_EQ:
        case TOK_NEQ:
        case TOK_AND:
        case TOK_OR:
            out->dt = D_T_INT;
            return 1;
        default:
            break;
        }
        if (!expr_type(bin->lhs, &l) || !expr_type(bin->rhs, &r)) {
            return 0;
        }
        type_decay(&l);
        type_decay(&r);
        if (bin->op == TOK_MINUS && l.ptr_depth > 0 && r.ptr_depth > 0) {
            out->dt = D_T_LONG;
            return 1;
        }
        if (r.ptr_depth > 0 && l.ptr_depth == 0 && bin->op == TOK_PLUS) {
            *out = r;
            return 1;
        }
        *out = l;
        /* Usual arithmetic conversions, roughly. */
        if (l.ptr_depth == 0 && r.ptr_depth == 0 && !is_assign_op(bin->op) &&
            (float_rank(r.dt) > float_rank(l.dt) ||
             (float_rank(r.dt) == 0 && float_rank(l.dt) == 0 && data_type_size[r.dt] > data_type_size[l.dt]))) {
            *out = r;
        }
        if (!is_assign_op(bin->op)) {
            type_promote(out);
        }
        return 1;
    }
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
        struct token    *fn   = fn_name_operand_end();
        bool             was  = in_sizeof;
        /* Operand may contain another sizeof. */
        struct ast_node *outer_node = sizeof_array_node;
        struct type      outer_type = sizeof_array_type;
        in_sizeof = 1;
        sizeof_array_node = NULL;
        struct ast_node *expr = parse_unary();
        in_sizeof = was;
        bool             ok   = expr_type(expr, &t);

        if (fn && tok_begin == fn && type_is_fn(&t)) {
            t.ptr_depth = 0;
        }

        /* Array, which is already converted to pointer. */
        if (expr == sizeof_array_node) {
            t  = sizeof_array_type;
            ok = 1;
        }
        sizeof_array_node = outer_node;
        sizeof_array_type = outer_type;

        if (expr->type == AST_SYMBOL) {
            struct ident *vla = ident_lookup(((struct ast_sym *) expr->ast)->value);
            if (vla && vla->vla_idx) {
                char name[64];
                snprintf(name, sizeof (name), "__vla%u", vla->vla_idx);
                ast_node_cleanup(expr);
                return sym(name, start);
            }
        }

        if (!ok) {
            parse_error_unsupported(start, "Sizes of expressions of this kind");
        }
        /* Structure name is borrowed. */
        if (t.type_name) {
            t.type_name = strdup(t.type_name);
        }
        ast_node_cleanup(expr);
    }

    /* Size of `void` and of function is 1 (GNU). */
    int32_t size = 1;
    if (start->type == TOK_ALIGNOF) {
        /* Alignment of array is alignment of its element. */
        uint64_t bytes = 0;
        uint64_t align = 1;
        t.dims_count = 0;
        if (t.dt != D_T_VOID || type_is_pointer(&t)) {
            type_layout(&t, start, &bytes, &align);
        }
        size = (int32_t) align;
    } else if (t.dt != D_T_VOID || type_is_pointer(&t)) {
        size = type_size(&t, start);
    }
    type_free(&t);

    return ast_int_init(size, start->line_no, start->col_no);
}

static struct ast_node *deref(struct ast_node *e, struct token *loc);

/* Call of function `name` with arguments. */
static struct ast_node *call_of(const char *name, ast_array_t *args, struct token *loc)
{
    return ast_fn_call_init(
        strdup(name),
        ast_compound_init(args->count, args->data, loc->line_no, loc->col_no),
        loc->line_no,
        loc->col_no
    );
}

/* va_start(ap, last), va_arg(ap, type), va_end(ap) and
   va_copy(dst, src) are calls of prelude functions. */
static struct ast_node *parse_va_builtin(struct token *t)
{
    ast_array_t args = {0};

    if (!ident_lookup(VA_START_FN)) {
        weak_compile_error(t->line_no, t->col_no, "Variable arguments require prelude of fcc driver");
    }

    require_char('(');

    if (!strcmp(t->data, "__builtin_va_start")) {
        if (!cur_fn_variadic) {
            weak_compile_error(t->line_no, t->col_no, "va_start() used in function with fixed arguments");
        }
        vector_push_back(args, parse_assignment());
        require_char(',');
        ast_node_cleanup(parse_assignment());
        require_char(')');
        vector_push_back(args, int_lit(8 * (cur_fn_gp_params < 6 ? cur_fn_gp_params : 6), t));
        /* Floating point registers are saved after 6 integer
           ones, 16 bytes each. */
        vector_push_back(args, int_lit(48 + 16 * (cur_fn_fp_params < 8 ? cur_fn_fp_params : 8), t));
        vector_push_back(args, sym(VA_REGS_OBJECT, t));
        vector_push_back(args, sym(VA_STACK_OBJECT, t));
        return call_of(VA_START_FN, &args, t);
    }

    if (!strcmp(t->data, "__builtin_va_arg")) {
        struct type type = {0};
        vector_push_back(args, parse_assignment());
        require_char(',');
        parse_type_name(&type);
        require_char(')');
        if (type.ptr_depth == 0 && type.dims_count == 0 && type.dt == D_T_STRUCT) {
            parse_error_unsupported(t, "Structure variable arguments");
        }
        /* `float` argument was promoted to `double`. */
        if (type.ptr_depth == 0 && type.dims_count == 0 && data_type_is_float(type.dt)) {
            struct type      d     = { .dt = D_T_DOUBLE, .ptr_depth = 1 };
            struct type      to    = { .dt = type.dt };
            struct ast_node *value = deref(cast_to_type(call_of(VA_ARG_FP_FN, &args, t), &d, t), t);
            type_free(&type);
            return to.dt == D_T_FLOAT ? cast_to_type(value, &to, t) : value;
        }
        ++type.ptr_depth;
        struct ast_node *value = deref(cast_to_type(call_of(VA_ARG_FN, &args, t), &type, t), t);
        type_free(&type);
        return value;
    }

    if (!strcmp(t->data, "__builtin_va_copy")) {
        vector_push_back(args, parse_assignment());
        require_char(',');
        vector_push_back(args, parse_assignment());
        require_char(')');
        return call_of(VA_COPY_FN, &args, t);
    }

    if (!strcmp(t->data, "__builtin_va_end")) {
        ast_node_cleanup(parse_assignment());
        require_char(')');
        /* Nothing to do, `va_end(ap);` is not unused expression. */
        struct ast_node *nop = int_lit(0, t);
        nop->void_cast = 1;
        return nop;
    }

    parse_error_unsupported(t, "Builtin function");
}

/* __builtin_offsetof(type, member-designator) is integer
   constant: `a.b[2].c` is offset of `a`, then of `b`, element
   2 of it, then `c` in its element (C11, 7.19). */
static struct ast_node *parse_offsetof(struct token *t)
{
    struct type type   = {0};
    struct type cur    = {0};
    uint64_t    offset = 0;
    /* Sum of offsets, which are not constant (GNU). */
    struct ast_node *dynamic = NULL;
    struct type      size    = { .dt = D_T_ULONG };

    require_char('(');
    parse_type_name(&type);
    require_char(',');

    cur = type;
    do {
        struct token  *field = require_token(TOK_SYMBOL);
        struct tag    *tag   = struct_tag_of(&cur, field);
        struct member *m     = tag_member(tag, field->data);

        if (!m) {
            weak_compile_error(field->line_no, field->col_no, "No member named `%s` in `struct %s`", field->data, tag->name);
        }

        offset += m->offset;
        cur = m->type;

        while (is_char('[')) {
            struct token    *b     = require_char('[');
            struct ast_node *index = parse_expr();
            int64_t          i     = 0;
            require_char(']');
            if (cur.dims_count == 0) {
                weak_compile_error(b->line_no, b->col_no, "Subscripted member is not an array");
            }
            type_deref(&cur);
            if (const_eval(index, &i)) {
                offset += (uint64_t) i * (uint64_t) type_size(&cur, b);
                ast_node_cleanup(index);
                continue;
            }
            struct ast_node *term = ast_binary_init(
                TOK_STAR, cast_to_type(index, &size, b),
                cast_to_type(int_lit(type_size(&cur, b), b), &size, b), b->line_no, b->col_no
            );
            dynamic = dynamic ? ast_binary_init(TOK_PLUS, dynamic, term, b->line_no, b->col_no) : term;
        }
    } while (accept(TOK_DOT));

    require_char(')');
    type_free(&type);

    struct ast_node *value = cast_to_type(ast_int_init((int64_t) offset, t->line_no, t->col_no), &size, t);
    return dynamic ? ast_binary_init(TOK_PLUS, dynamic, value, t->line_no, t->col_no) : value;
}

/* Whether types are compatible (C11, 6.2.7). Qualifiers are not
   known here, they are ignored. */
static bool type_is_same(const struct type *l, const struct type *r)
{
    bool same = l->dt == r->dt && l->ptr_depth == r->ptr_depth && l->dims_count == r->dims_count &&
                !strcmp(l->type_name ? l->type_name : "", r->type_name ? r->type_name : "");
    for (uint16_t i = 0; same && i < l->dims_count; ++i) {
        same = l->dims[i] == r->dims[i] || l->dims[i] < 0 || r->dims[i] < 0;
    }
    return same;
}

/* Skip expression without comma operator. */
static void skip_assignment()
{
    uint32_t depth = 0;

    while (depth > 0 || (!is_char(',') && !is_char(')'))) {
        if (is(TOK_EOF)) {
            require_char(')');
        }
        if (is_char('(') || is_char('[') || is_char('{')) { ++depth; }
        if (is_char(')') || is_char(']') || is_char('}')) { --depth; }
        peek_next();
    }
}

/* _Generic (expr, type: expr, ..., default: expr) (C11, 6.5.1.1).
   It is replaced with the selected expression, other ones are not
   parsed at all, as they have no effect. `long` and `long long`
   are the same type here, so the first association which fits is
   taken, and repeated ones are not an error. */
static struct ast_node *parse_generic(struct token *t)
{
    struct type   ctrl        = {0};
    struct token *selected    = NULL;
    struct token *by_default  = NULL;

    require_char('(');
    struct ast_node *e = parse_assignment();
    if (!expr_type(e, &ctrl)) {
        parse_error_unsupported(t, "Generic selections by expressions of this kind");
    }
    type_decay(&ctrl);
    /* Name of type is borrowed from the expression. */
    ctrl.type_name = ctrl.type_name ? strdup(ctrl.type_name) : NULL;
    if (e == sizeof_array_node) {
        sizeof_array_node = NULL;
    }
    ast_node_cleanup(e);

    require_char(',');
    do {
        if (is(TOK_DEFAULT)) {
            struct token *d = peek_next();
            if (by_default) {
                weak_compile_error(d->line_no, d->col_no, "Duplicate `default` in generic selection");
            }
            require_char(':');
            by_default = tok_begin;
        } else {
            struct type assoc = {0};
            parse_type_name(&assoc);
            require_char(':');
            if (!selected && type_is_same(&ctrl, &assoc)) {
                selected = tok_begin;
            }
            type_free(&assoc);
        }
        skip_assignment();
    } while (accept(TOK_COMMA));

    struct token *end = tok_begin;
    require_char(')');
    type_free(&ctrl);

    if (!selected) {
        selected = by_default;
    }
    if (!selected) {
        weak_compile_error(t->line_no, t->col_no, "No association of generic selection fits type of expression");
    }

    tok_begin = selected;
    struct ast_node *value = parse_assignment();
    if (!is_char(',')) {
        require_char(')');
    }
    tok_begin = end;
    require_char(')');
    return value;
}

/* __builtin_types_compatible_p(type, type) (GNU) is integer
   constant. Qualifiers are ignored. */
static struct ast_node *parse_types_compatible(struct token *t)
{
    struct type l = {0};
    struct type r = {0};

    require_char('(');
    parse_type_name(&l);
    require_char(',');
    parse_type_name(&r);
    require_char(')');

    bool same = type_is_same(&l, &r);
    type_free(&l);
    type_free(&r);

    return int_lit(same, t);
}

/* Name of symbol of function `name`, if it has asm label. */
static const char *fn_asm_name(const char *name)
{
    struct ident *id = ident_lookup(name);
    return id && id->kind == IDENT_FUNCTION ? id->asm_name : NULL;
}

/* Pointer to function `id`. */
static struct ast_node *fn_designator(struct ast_node *sym, struct ident *id, struct token *loc)
{
    struct ast_sym *s = sym->ast;
    if (fn_asm_name(s->value)) {
        char *asm_name = strdup(fn_asm_name(s->value));
        weak_free(s->value);
        s->value = asm_name;
    }

    struct type fn = {0};
    fn_type_make(&fn, &id->type, fn_signature(id->params, id->params_count));
    fn.ptr_depth = 1;
    struct ast_node *value = cast_to_type(sym, &fn, loc);
    type_free(&fn);
    return value;
}

static bool is_fn_pointer(struct ast_node *e)
{
    struct type t = {0};
    return expr_type(e, &t) && type_is_fn(&t) && t.ptr_depth == 1;
}

static struct ast_node *parse_stmt_expr(struct token *t);

static struct ast_node *parse_primary()
{
    struct token *t = peek_current();

    switch (t->type) {
    case TOK_SYMBOL: {
        peek_next();

        /* Name of function (C11, 6.4.2.2). */
        if (!strcmp(t->data, "__func__") || !strcmp(t->data, "__FUNCTION__") ||
            !strcmp(t->data, "__PRETTY_FUNCTION__")) {
            const char *name = cur_fn_name ? cur_fn_name : "";
            return ast_string_init(strlen(name), strdup(name), t->line_no, t->col_no);
        }

        if (!strncmp(t->data, "__builtin_va_", 13) && is_char('(')) {
            return parse_va_builtin(t);
        }

        if (!strcmp(t->data, "__builtin_offsetof") && is_char('(')) {
            return parse_offsetof(t);
        }

        if (!strcmp(t->data, "__builtin_types_compatible_p") && is_char('(')) {
            return parse_types_compatible(t);
        }

        struct ident *id = ident_lookup(t->data);
        if (id && id->kind == IDENT_ENUM_CONST) {
            return ast_int_init(id->value, t->line_no, t->col_no);
        }
        if (id && id->kind == IDENT_TYPEDEF) {
            weak_compile_error(t->line_no, t->col_no, "Unexpected type name `%s`", t->data);
        }
        /* `f() __asm__ ("name")` declares `f`, not `name`. AST
           keeps the prototype as `name`, so reject it here. */
        if (!id && ident_lookup_fn(t->data)) {
            weak_compile_error(t->line_no, t->col_no, "%s `%s` not found",
                               is_char('(') ? "Function" : "Variable", t->data);
        }

        if (!id && ident_lookup_fn(t->data)) {
            weak_compile_error(t->line_no, t->col_no, "%s `%s` not found", is_char('(') ? "Function" : "Variable", t->data);
        }

        struct ast_node *sym = ast_sym_init(strdup(t->data), t->line_no, t->col_no);

        /* Function designator, which is not called, is pointer
           to function. */
        if (id && id->kind == IDENT_FUNCTION && !is_char('(')) {
            return fn_designator(sym, id, t);
        }

        /* Array of structures is array of bytes, its value is
           pointer to the first structure. */
        if (id && id->kind == IDENT_OBJECT && id->type.dt == D_T_STRUCT &&
            id->type.ptr_depth == 0 && id->type.dims_count > 0) {
            struct type pt = id->type;
            type_decay(&pt);
            struct ast_node *ptr = cast_to_type(sym, &pt, t);
            if (in_sizeof) {
                sizeof_array_node = ptr;
                sizeof_array_type = id->type;
            }
            return ptr;
        }
        return sym;
    }
    case TOK_INT_LITERAL:
        peek_next();
        return parse_int_literal(t);
    case TOK_FLOAT_LITERAL: {
        peek_next();
        struct ast_node *lit = ast_float_init(strtod(t->data, NULL), t->line_no, t->col_no);
        char             sfx = t->data[strlen(t->data) - 1];
        /* 1.0f has type `float`, the value is rounded by the IR
           generator. */
        if (sfx == 'f' || sfx == 'F') {
            struct type ft = { .dt = D_T_FLOAT };
            return cast_to_type(lit, &ft, t);
        }
        return lit;
    }
    case TOK_CHAR_LITERAL:
        return parse_char_literal();
    case TOK_STRING_LITERAL:
        return parse_string_literal();
    case TOK_WIDE_STRING_LITERAL:
        return parse_wide_string_literal();
    case TOK_WIDE_CHAR_LITERAL:
        return parse_wide_char_literal();
    case TOK_OPEN_PAREN: {
        peek_next();
        /* GNU statement expression: ({ ...; value; }). */
        if (is_char('{')) {
            struct ast_node *expr = parse_stmt_expr(t);
            require_char(')');
            return expr;
        }
        struct ast_node *expr = parse_expr();
        require_char(')');
        return expr;
    }
    case TOK_GENERIC:
        peek_next();
        return parse_generic(t);
    default:
        weak_compile_error(
            t->line_no,
            t->col_no,
            "Expression expected, got `%s`",
            tok_to_string(t->type)
        );
    }
}

static struct ast_node *object_address(struct ast_node *e, struct token *loc);

/* Argument of call through pointer converted to type of parameter,
   which is NULL for variable argument (C11, 6.5.2.2). */
static struct ast_node *indirect_arg(struct ast_node *arg, struct type *param, struct token *loc)
{
    struct type at = {0};

    if (!param) {
        struct type dt = { .dt = D_T_DOUBLE };
        bool is_float = expr_type(arg, &at) && at.dt == D_T_FLOAT && at.ptr_depth == 0 && at.dims_count == 0;
        return is_float ? cast_to_type(arg, &dt, loc) : arg;
    }

    /* Structure is passed by address. */
    if (param->dt == D_T_STRUCT && param->ptr_depth == 0) {
        return char_ptr(object_address(arg, loc), loc);
    }

    /* Literals of direct calls are converted by semantic analysis,
       which knows the function. */
    if ((arg->type == AST_INT || arg->type == AST_CHAR) && type_is_arith(param) && param->dt != D_T_INT) {
        return cast_to_type(arg, param, loc);
    }

    return convert_to(arg, param, loc);
}

/* Call through pointer to function. */
static struct ast_node *parse_indirect_call(struct ast_node *callee, struct token *loc)
{
    struct type fn   = {0};
    struct type ret  = {0};
    ast_array_t args = {0};

    if (!expr_type(callee, &fn) || !type_is_fn(&fn) || fn.ptr_depth > 1) {
        weak_compile_error(loc->line_no, loc->col_no, "Called object is not a function");
    }

    fn_type_ret(&fn, &ret);

    require_char('(');
    while (!is_char(')')) {
        vector_push_back(args, parse_assignment());
        if (!accept(TOK_COMMA)) {
            break;
        }
    }
    require_char(')');

    const char *at    = NULL;
    bool        named = 1;
    vector_foreach(args, i) {
        struct type pt = {0};
        named = named && fn_type_param(&fn, &at, &pt);
        vector_at(args, i) = indirect_arg(vector_at(args, i), named ? &pt : NULL, loc);
    }

    /* Structure is written to temporary, whose address is the
       hidden first argument, as in direct calls. */
    char        tmp_name[64] = {0};
    struct type object       = {0};
    if (type_is_struct_object(&ret)) {
        struct token tmp = *loc;
        snprintf(tmp_name, sizeof (tmp_name), "__result%u", ++tmp_idx);
        tmp.data = tmp_name;
        type_copy(&object, &ret);
        vector_push_back(pending, make_decl(&object, &tmp, NULL, NULL, loc->line_no, loc->col_no));
        ident_put_typed(tmp_name, IDENT_OBJECT, &object);

        ret.ptr_depth = 1;
        vector_push_back(args, NULL);
        memmove(args.data + 1, args.data, (args.count - 1) * sizeof (struct ast_node *));
        vector_at(args, 0) = cast_to_type(sym(tmp_name, loc), &ret, loc);
    }

    struct ast_node *call = ast_fn_call_init(
        strdup(""),
        ast_compound_init(args.count, args.data, callee->line_no, callee->col_no),
        callee->line_no,
        callee->col_no
    );
    struct ast_fn_call *c = call->ast;
    c->callee        = callee;
    c->ret_dt        = ret.dt;
    c->ret_ptr_depth = ret.ptr_depth;

    /* Pointer keeps the name of type it points to. */
    if (ret.ptr_depth > 0 && ret.type_name) {
        call = cast_to_type(call, &ret, loc);
    }

    /* Value is the structure, which pointer is returned. */
    if (tmp_name[0]) {
        call = deref(call, loc);
    }

    type_free(&ret);
    return call;
}

static struct ast_node *parse_fn_call(struct ast_node *callee)
{
    struct token *loc_tok = peek_current();

    if (callee->type != AST_SYMBOL) {
        return parse_indirect_call(callee, loc_tok);
    }

    struct ast_sym *sym  = callee->ast;
    struct ident   *id   = ident_lookup(sym->value);
    ast_array_t     args = {0};

    /* Otherwise type analysis reports, that object is not
       a function. */
    if (id && id->kind == IDENT_OBJECT && type_is_fn(&id->type)) {
        return parse_indirect_call(callee, loc_tok);
    }

    require_char('(');

    while (!is_char(')')) {
        vector_push_back(args, parse_assignment());
        if (!accept(TOK_COMMA)) {
            break;
        }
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

    /* Stack frame has fixed size, prelude of fcc driver
       allocates memory of alloca() from heap. */
    if ((!strcmp(sym->value, "alloca") || !strcmp(sym->value, "__builtin_alloca")) && ident_lookup(ALLOCA_FN)) {
        weak_free(sym->value);
        sym->value = strdup(ALLOCA_FN);
    }

    /* Whether argument is known to be constant (GNU). */
    if (!strcmp(sym->value, "__builtin_constant_p") && args.count == 1) {
        int64_t          v     = 0;
        struct ast_node *arg   = vector_at(args, 0);
        struct ast_node *value = ast_int_init(
            arg->type == AST_STRING || arg->type == AST_FLOAT || const_eval(arg, &v),
            callee->line_no, callee->col_no
        );
        ast_node_cleanup(arg);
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

    struct ident *fn   = ident_lookup(sym->value);
    struct token  loc  = { .line_no = callee->line_no, .col_no = callee->col_no };
    char          ret[64] = {0};
    struct type   ret_type = {0};

    if (fn && fn->kind == IDENT_FUNCTION) {
        /* Structure is passed by address. */
        for (uint32_t i = 0; i < fn->params_count && i < args.count; ++i) {
            struct type *pt = &fn->params[i];
            vector_at(args, i) = convert_to(vector_at(args, i), pt, &loc);
            if (type_is_struct_object(pt)) {
                struct type ptr = *pt;
                ++ptr.ptr_depth;
                vector_at(args, i) = cast_to_type(object_address(vector_at(args, i), &loc), &ptr, &loc);
            }
        }

        /* Variable arguments of type `float` are promoted to
           `double` (C11, 6.5.2.2). */
        for (uint32_t i = fn->params_count; i < args.count; ++i) {
            struct type at = {0};
            if (expr_type(vector_at(args, i), &at) && at.dt == D_T_FLOAT &&
                at.ptr_depth == 0 && at.dims_count == 0) {
                struct type dt = { .dt = D_T_DOUBLE };
                vector_at(args, i) = cast_to_type(vector_at(args, i), &dt, &loc);
            }
        }

        /* Result is written to temporary. */
        if (fn->sret) {
            struct token tmp = loc;
            snprintf(ret, sizeof (ret), "__result%u", ++tmp_idx);
            tmp.data = ret;
            type_copy(&ret_type, &fn->type);
            vector_push_back(pending, make_decl(&ret_type, &tmp, NULL, NULL, loc.line_no, loc.col_no));
            /* `fn` is invalid after that. */
            ident_put_typed(ret, IDENT_OBJECT, &ret_type);
            fn = NULL;

            struct type ptr = ret_type;
            ++ptr.ptr_depth;
            vector_push_back(args, NULL);
            memmove(args.data + 1, args.data, (args.count - 1) * sizeof (struct ast_node *));
            vector_at(args, 0) = cast_to_type(ast_sym_init(strdup(ret), loc.line_no, loc.col_no), &ptr, &loc);
        }
    }

    /* Function is called by name of its symbol. */
    const char      *symbol = fn_asm_name(sym->value) ? fn_asm_name(sym->value) : sym->value;
    struct ast_node *call   = ast_fn_call_init(
        strdup(symbol),
        ast_compound_init(args.count, args.data, callee->line_no, callee->col_no),
        callee->line_no,
        callee->col_no
    );

    ast_node_cleanup(callee);

    /* Value is the structure, which pointer is returned. */
    if (ret[0]) {
        struct type ptr = ret_type;
        ++ptr.ptr_depth;
        struct ast_node *value = deref(cast_to_type(call, &ptr, &loc), &loc);
        type_free(&ret_type);
        return value;
    }

    return call;
}

/**********************************************
 **      Lowering of member access and       **
 **      pointer arithmetic                  **
 **********************************************/
static struct ast_node *cast_to_type(struct ast_node *e, struct type *t, struct token *loc)
{
    /* Pointer conversion of pointer conversion is one conversion. */
    if (e->type == AST_IMPLICIT_CAST && t->ptr_depth > 0 &&
        ((struct ast_implicit_cast *) e->ast)->ptr_depth > 0) {
        struct ast_implicit_cast *c = e->ast;
        /* It is not array value any more. */
        if (e == sizeof_array_node) {
            sizeof_array_node = NULL;
        }
        /* Name may be borrowed by expr_type() result. */
        if (c->type_name) {
            vector_push_back(borrowed_names, c->type_name);
        }
        c->to = t->dt;
        c->ptr_depth = t->ptr_depth;
        c->type_name = t->type_name ? strdup(t->type_name) : NULL;
        return e;
    }

    struct ast_node          *cast = ast_implicit_cast_init(t->dt, e, loc->line_no, loc->col_no);
    struct ast_implicit_cast *c    = cast->ast;
    c->ptr_depth = t->ptr_depth;
    c->type_name = t->type_name ? strdup(t->type_name) : NULL;
    return cast;
}

/* (char *) e, address in bytes. */
static struct ast_node *char_ptr(struct ast_node *e, struct token *loc)
{
    struct type t = { .dt = D_T_CHAR, .ptr_depth = 1 };
    return cast_to_type(e, &t, loc);
}

static struct ast_node *deref(struct ast_node *e, struct token *loc)
{
    return ast_unary_init(AST_PREFIX_UNARY, TOK_STAR, e, loc->line_no, loc->col_no);
}

static struct ast_node *int_lit(int64_t v, struct token *loc)
{
    return ast_int_init(v, loc->line_no, loc->col_no);
}

/* Size of object, which pointer of type `t` points to. */
static uint64_t pointee_size(struct type *t, struct token *loc)
{
    struct type e = *t;
    uint64_t    size = 0;
    uint64_t    align = 0;

    if (type_is_row(&e)) {
        type_deref(&e);
        type_layout(&e, loc, &size, &align);
        return size;
    }

    type_deref(&e);
    /* Arithmetic on `void *` is done in bytes (GNU). */
    if (e.ptr_depth == 0 && e.dims_count == 0 && e.dt == D_T_VOID) {
        return 1;
    }
    type_layout(&e, loc, &size, &align);
    return size;
}

/* Value of object of type `t` at address `p` (char *): array
   is converted to pointer, others are read through pointer. */
static struct ast_node *value_at_inner(struct ast_node *p, struct type *t, struct token *loc);

static struct ast_node *value_at(struct ast_node *p, struct type *t, struct token *loc)
{
    struct ast_node *value = value_at_inner(p, t, loc);

    if (in_sizeof && t->dims_count > 0) {
        sizeof_array_node = value;
        sizeof_array_type = *t;
    }
    if (t->dims_count > 0) {
        struct array_value a = { .node = value, .type = *t };
        vector_push_back(array_values, a);
    }
    return value;
}

static struct ast_node *value_at_inner(struct ast_node *p, struct type *t, struct token *loc)
{
    struct type v = *t;

    /* Array value is pointer to its first element, which
       is a row of multidimensional array. */
    if (v.dims_count > 1) {
        struct type      row   = {0};
        struct type      inner = v;
        memmove(inner.dims, inner.dims + 1, --inner.dims_count * sizeof (int32_t));
        row_type_make(&row, &inner);
        struct ast_node *value = cast_to_type(p, &row, loc);
        type_free(&row);
        return value;
    }
    if (v.dims_count > 0) {
        type_decay(&v);
        return cast_to_type(p, &v, loc);
    }

    ++v.ptr_depth;
    return deref(cast_to_type(p, &v, loc), loc);
}

/* Address (char *) of object of structure type. */
static struct ast_node *object_address(struct ast_node *e, struct token *loc)
{
    if (e->type == AST_PREFIX_UNARY && ((struct ast_unary *) e->ast)->op == TOK_STAR) {
        struct ast_unary *u = e->ast;
        struct ast_node  *p = u->operand;
        u->operand = NULL;
        ast_node_cleanup(e);
        return char_ptr(p, loc);
    }
    if (e->type == AST_SYMBOL) {
        return char_ptr(e, loc);
    }

    weak_compile_error(loc->line_no, loc->col_no, "Cannot take address of structure value");
}

static struct tag *struct_tag_of(struct type *t, struct token *loc)
{
    if (t->dt != D_T_STRUCT || t->ptr_depth != 0 || t->dims_count != 0 || !t->type_name)
        weak_compile_error(loc->line_no, loc->col_no, "Request for member in something not a structure or union");

    struct tag *tag = tag_lookup(t->type_name);
    if (!tag || !tag->complete)
        weak_compile_error(loc->line_no, loc->col_no, "Incomplete type `struct %s`", t->type_name);
    return tag;
}

/* Bit-field values: `(__bfN = unit address, field value)`, which
   are turned into stores to the unit by assignments. */
struct bitfield_value {
    struct ast_node *node;
    char             ptr[32];
    struct type      unit;
    uint32_t         width;
    uint32_t         off;
};
static vector_t(struct bitfield_value) bitfield_values;

/* Value of field of unit, which `ptr` points to:

     unsigned: (T) (((unsigned long) *ptr >> off) & mask)
     signed:   (T) (((long) *ptr << (64 - off - width)) >> (64 - width)) */
static struct ast_node *bitfield_read(const char *ptr, struct type *unit, uint32_t width, uint32_t off, struct token *loc)
{
    struct type      p     = *unit;
    struct type      t     = *unit;
    struct ast_node *value = NULL;

    p.type_name = NULL;
    t.type_name = NULL;
    ++p.ptr_depth;

    struct ast_node *u = deref(cast_to_type(sym(ptr, loc), &p, loc), loc);

    if (data_type_is_unsigned(unit->dt) || unit->dt == D_T_BOOL) {
        value = bin(TOK_BIT_AND, bin(TOK_SHR, ulong_value(u, loc), int_lit(off, loc), loc),
                    int_lit(bitfield_mask(width), loc), loc);
    } else {
        struct type l = { .dt = D_T_LONG };
        value = bin(TOK_SHR, bin(TOK_SHL, cast_to_type(u, &l, loc), int_lit(64 - off - width, loc), loc),
                    int_lit(64 - width, loc), loc);
    }
    return cast_to_type(value, &t, loc);
}

static struct ast_node *comma_of(ast_array_t *list, struct token *loc)
{
    struct ast_node *comma = ast_compound_init(list->count, list->data, loc->line_no, loc->col_no);
    ((struct ast_compound *) comma->ast)->is_comma = 1;
    return comma;
}

/* Pointer to storage unit, which is declared before statement. */
static void bitfield_ptr_decl(char *name, size_t size, struct type *unit, struct token *loc)
{
    struct type p = *unit;
    p.type_name = NULL;
    p.ptr_depth = 1;
    snprintf(name, size, "__bf%u", ++tmp_idx);
    struct token n = *loc;
    n.data = name;
    vector_push_back(pending, make_decl(&p, &n, NULL, NULL, loc->line_no, loc->col_no));
    ident_put_typed(name, IDENT_OBJECT, &p);
}

static struct ast_node *bitfield_access(struct ast_node *addr, struct member *m, struct token *loc)
{
    struct bitfield_value b = { .unit = m->type };
    struct type           p = m->type;
    ast_array_t           l = {0};

    type_bitfield(&m->type, &b.width, &b.off);
    b.unit.type_name = NULL;
    p.type_name = NULL;
    ++p.ptr_depth;

    bitfield_ptr_decl(b.ptr, sizeof (b.ptr), &b.unit, loc);
    vector_push_back(l, bin(TOK_ASSIGN, sym(b.ptr, loc), cast_to_type(addr, &p, loc), loc));
    vector_push_back(l, bitfield_read(b.ptr, &b.unit, b.width, b.off, loc));

    b.node = comma_of(&l, loc);
    vector_push_back(bitfield_values, b);
    return b.node;
}

static struct bitfield_value *bitfield_of(struct ast_node *e)
{
    vector_foreach(bitfield_values, i) {
        if (vector_at(bitfield_values, i).node == e) {
            return &vector_at(bitfield_values, i);
        }
    }
    return NULL;
}

static enum token_type parse_assign_op(enum token_type op);
static struct ast_node *make_binary(enum token_type op, struct ast_node *l, struct ast_node *r, struct token *loc);

/* Store to bit-field `lhs`, which is value of bitfield_access():

     (__bfN = address, __bvN = new value, *__bfN = unit with new
      field, field value) or `old field value` for postfix. */
static struct ast_node *bitfield_write(
    struct ast_node *lhs,
    enum token_type  op,
    struct ast_node *rhs,
    bool             postfix,
    struct token    *loc
) {
    struct bitfield_value b    = *bitfield_of(lhs);
    struct ast_compound  *c    = lhs->ast;
    ast_array_t           l    = {0};
    struct type           p    = b.unit;
    char                  v[32];
    char                  old[32];

    ++p.ptr_depth;

    /* Address of unit is computed once. */
    vector_push_back(l, c->stmts[0]);
    c->stmts[0] = NULL;
    c->size = 1;
    ast_node_cleanup(lhs);

    struct token n = *loc;
    snprintf(v, sizeof (v), "__bv%u", ++tmp_idx);
    n.data = v;
    vector_push_back(pending, make_decl(&b.unit, &n, NULL, NULL, loc->line_no, loc->col_no));
    ident_put_typed(v, IDENT_OBJECT, &b.unit);

    if (postfix) {
        snprintf(old, sizeof (old), "__bo%u", ++tmp_idx);
        n.data = old;
        vector_push_back(pending, make_decl(&b.unit, &n, NULL, NULL, loc->line_no, loc->col_no));
        ident_put_typed(old, IDENT_OBJECT, &b.unit);
        vector_push_back(l, bin(TOK_ASSIGN, sym(old, loc), bitfield_read(b.ptr, &b.unit, b.width, b.off, loc), loc));
    }

    struct ast_node *value = op == TOK_ASSIGN
        ? rhs
        : make_binary(parse_assign_op(op), bitfield_read(b.ptr, &b.unit, b.width, b.off, loc), rhs, loc);
    vector_push_back(l, bin(TOK_ASSIGN, sym(v, loc), convert_to(value, &b.unit, loc), loc));

    int64_t          mask   = bitfield_mask(b.width);
    int64_t          clear  = ~(int64_t) ((uint64_t) mask << b.off);
    struct ast_node *keep   = bin(TOK_BIT_AND, ulong_value(deref(cast_to_type(sym(b.ptr, loc), &p, loc), loc), loc), int_lit(clear, loc), loc);
    struct ast_node *field  = bin(TOK_SHL, bin(TOK_BIT_AND, ulong_value(sym(v, loc), loc), int_lit(mask, loc), loc), int_lit(b.off, loc), loc);
    struct ast_node *unit   = cast_to_type(bin(TOK_BIT_OR, keep, field, loc), &b.unit, loc);
    vector_push_back(l, bin(TOK_ASSIGN, deref(cast_to_type(sym(b.ptr, loc), &p, loc), loc), unit, loc));

    vector_push_back(l, postfix ? sym(old, loc) : bitfield_read(b.ptr, &b.unit, b.width, b.off, loc));
    return comma_of(&l, loc);
}

/* s.f is *(T *) ((char *) &s + offset of f). */
static struct ast_node *member_access(struct ast_node *object, struct token *field, struct token *loc)
{
    struct type  t   = {0};

    if (!expr_type(object, &t)) {
        weak_compile_error(loc->line_no, loc->col_no, "Request for member `%s` in expression of unknown type", field->data);
    }

    struct tag    *tag = struct_tag_of(&t, field);
    struct member *m   = tag_member(tag, field->data);

    if (!m) {
        weak_compile_error(field->line_no, field->col_no, "No member named `%s` in `struct %s`", field->data, tag->name);
    }

    struct ast_node *p = object_address(object, loc);
    if (m->offset) {
        p = ast_binary_init(TOK_PLUS, p, int_lit(m->offset, field), field->line_no, field->col_no);
    }

    uint32_t width = 0;
    uint32_t off   = 0;
    if (type_bitfield(&m->type, &width, &off)) {
        return bitfield_access(p, m, field);
    }

    return value_at(p, &m->type, field);
}

/* Whether array or pointer named `e` is subscripted as before:
   one dimensional array or pointer of scalars, whose elements
   are addressed by code generator. */
static bool is_plain_subscript(struct ast_node *e)
{
    if (e->type != AST_SYMBOL) {
        return 0;
    }

    struct ident *id = ident_lookup(((struct ast_sym *) e->ast)->value);
    if (!id || id->kind != IDENT_OBJECT) {
        return 0;
    }

    struct type *t = &id->type;
    bool scalar = t->dt != D_T_STRUCT && t->dt != D_T_VOID;

    /* Element of pointer to array is array. */
    if (type_has_row(t)) {
        return 0;
    }

    if (t->dims_count == 1) {
        return scalar || t->ptr_depth > 0;
    }
    return t->dims_count == 0 && t->ptr_depth > 0 && (scalar || t->ptr_depth > 1);
}

/* Access with list of indices, checked by type analysis. */
static struct ast_node *promote_bool(struct ast_node *e, struct token *loc);

static struct ast_node *merged_access(struct ast_node *array, ast_array_t *idxs)
{
    struct ast_sym  *sym    = array->ast;
    struct ast_node *access = ast_array_access_init(
        strdup(sym->value),
        ast_compound_init(idxs->count, idxs->data, array->line_no, array->col_no),
        array->line_no,
        array->col_no
    );

    ast_node_cleanup(array);
    return access;
}

/* a[i][j] of `T a[N][M]` is *(T *) ((char *) a + (i * M + j) * sizeof (T)).
   All indices are read at once, partial access gives pointer
   to the first element of the row. */
static struct ast_node *multidim_access(struct ast_node *array, struct ast_node *first, struct token *t)
{
    struct type at = {0};
    ast_array_t idxs = {0};

    expr_type(array, &at);
    vector_push_back(idxs, first);

    while (is_char('[')) {
        require_char('[');
        vector_push_back(idxs, promote_bool(parse_expr(), t));
        require_char(']');
    }

    /* Too many indices are reported by type analysis. */
    if (idxs.count > at.dims_count) {
        return merged_access(array, &idxs);
    }

    struct type elem = at;
    elem.dims_count = 0;
    uint64_t elem_size = type_size(&elem, t);

    uint64_t         count = idxs.count;
    struct ast_node *off   = NULL;
    for (uint64_t k = 0; k < idxs.count; ++k) {
        uint64_t stride = elem_size;
        for (uint16_t d = k + 1; d < at.dims_count; ++d) {
            stride *= at.dims[d];
        }
        struct ast_node *term = stride == 1
            ? vector_at(idxs, k)
            : ast_binary_init(TOK_STAR, vector_at(idxs, k), int_lit(stride, t), t->line_no, t->col_no);
        off = off ? ast_binary_init(TOK_PLUS, off, term, t->line_no, t->col_no) : term;
    }
    vector_free(idxs);

    struct ast_node *p = ast_binary_init(TOK_PLUS, char_ptr(array, t), off, t->line_no, t->col_no);

    /* Row, if there are fewer indices than dimensions. */
    elem.dims_count = at.dims_count - count;
    memmove(elem.dims, at.dims + count, elem.dims_count * sizeof (int32_t));

    return value_at(p, &elem, t);
}

/* `bool` operand of arithmetic is `int` (C11, 6.3.1.1). */
static struct ast_node *promote_bool(struct ast_node *e, struct token *loc)
{
    struct type t = {0};
    if (expr_type(e, &t) && t.dt == D_T_BOOL && t.ptr_depth == 0 && t.dims_count == 0) {
        struct type i = { .dt = D_T_INT };
        return cast_to_type(e, &i, loc);
    }
    return e;
}

/* array[idx] */
static struct ast_node *make_subscript(struct ast_node *array, struct ast_node *idx, struct token *t)
{
    struct type st = {0};

    idx = promote_bool(idx, t);

    /* Element of vector (GNU): ((T *) &v)[idx]. */
    if (expr_type(array, &st) && type_is_vector(&st)) {
        struct type elem = *vector_elements(&st);
        type_decay(&elem);
        array = cast_to_type(object_address(array, t), &elem, t);
    }

    if (array->type == AST_SYMBOL && expr_type(array, &st)) {
        /* Error is reported by type analysis. */
        if (!type_is_pointer(&st)) {
            ast_array_t idxs = {0};
            vector_push_back(idxs, idx);
            return merged_access(array, &idxs);
        }
        if (st.dims_count > 1) {
            return multidim_access(array, idx, t);
        }
    }

    if (is_plain_subscript(array)) {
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

    struct type at = {0};
    if (!expr_type(array, &at) || !type_is_pointer(&at)) {
        weak_compile_error(t->line_no, t->col_no, "Subscripted value is neither array nor pointer");
    }

    struct type et = at;
    type_deref(&et);

    uint64_t size = pointee_size(&at, t);
    struct ast_node *off = size == 1 ? idx : ast_binary_init(TOK_STAR, idx, int_lit(size, t), t->line_no, t->col_no);
    struct ast_node *p   = ast_binary_init(TOK_PLUS, char_ptr(array, t), off, t->line_no, t->col_no);

    return value_at(p, &et, t);
}

static struct ast_node *parse_array_access(struct ast_node *array)
{
    struct token    *t   = require_char('[');
    struct ast_node *idx = parse_expr();
    require_char(']');

    return make_subscript(array, idx, t);
}


/* Vectors are only copied, converted and subscripted. */
static void reject_vector(struct ast_node *e, struct token *loc)
{
    struct type t = {0};
    if (expr_type(e, &t) && type_is_vector(&t)) {
        parse_error_unsupported(loc, "Arithmetic operations on vectors");
    }
}

/* Usual arithmetic conversions (C11, 6.3.1.8): integer
   operand `e` of arithmetic operator with floating point
   operand `other` is converted to floating point. */
static struct ast_node *float_operand(enum token_type op, struct ast_node *e, struct ast_node *other, struct token *loc)
{
    struct type et = {0};
    struct type ot = {0};

    if (op == TOK_AND || op == TOK_OR || op == TOK_SHL || op == TOK_SHR ||
        !expr_type(e, &et) || !expr_type(other, &ot) ||
        !(type_is_arith(&et) || type_is_bool(&et)) ||
        !type_is_arith(&ot) || float_rank(ot.dt) <= float_rank(et.dt)) {
        return e;
    }

    /* Literal is double already. */
    if (e->type == AST_FLOAT) {
        return e;
    }

    if (e->type == AST_INT && ot.dt == D_T_DOUBLE) {
        double           v = (double) ((struct ast_int *) e->ast)->value;
        struct ast_node *f = ast_float_init(v, e->line_no, e->col_no);
        ast_node_cleanup(e);
        return f;
    }

    struct type t = { .dt = ot.dt };
    return cast_to_type(e, &t, loc);
}

/* Operand of type `bool` next to operand of other type is
   promoted to `int` (C11, 6.3.1.1). */
static struct ast_node *to_bool(struct ast_node *e);

static struct ast_node *make_binary(enum token_type op, struct ast_node *l, struct ast_node *r, struct token *loc)
{
    reject_vector(l, loc);
    reject_vector(r, loc);

    if (op == TOK_AND || op == TOK_OR) {
        /* Floating point operand is compared with 0. */
        struct type t = {0};
        if (expr_type(l, &t) && type_is_arith(&t) && data_type_is_float(t.dt)) {
            l = to_bool(l);
        }
        if (expr_type(r, &t) && type_is_arith(&t) && data_type_is_float(t.dt)) {
            r = to_bool(r);
        }
    } else {
        struct type lt = {0};
        struct type rt = {0};
        bool        lb = expr_type(l, &lt) && type_is_bool(&lt);
        bool        rb = expr_type(r, &rt) && type_is_bool(&rt);

        /* Integer promotion (C11, 6.3.1.1). Comparison of two
           `bool` does not need it. */
        bool compare = op == TOK_EQ || op == TOK_NEQ || op == TOK_LT ||
                       op == TOK_GT || op == TOK_LE  || op == TOK_GE;
        if (lb != rb || !compare) {
            struct type i = { .dt = D_T_INT };
            if (lb) {
                l = cast_to_type(l, &i, loc);
            }
            if (rb) {
                r = cast_to_type(r, &i, loc);
            }
        }
    }

    /* Multidimensional array compared with pointer to its row. */
    struct type pl = {0};
    struct type pr = {0};
    if (expr_type(l, &pl) && expr_type(r, &pr)) {
        if (type_is_row(&pl)) {
            r = convert_to(r, &pl, loc);
        } else if (type_is_row(&pr)) {
            l = convert_to(l, &pr, loc);
        }
    }

    l = float_operand(op, l, r, loc);
    r = float_operand(op, r, l, loc);
    return ast_binary_init(op, l, r, loc->line_no, loc->col_no);
}

/* Pointer arithmetic (C11, 6.5.6) is done in bytes:
   p + i is (T *) ((char *) p + i * sizeof (T)),
   p - q is ((char *) p - (char *) q) / sizeof (T). */
static struct ast_node *make_additive(enum token_type op, struct ast_node *l, struct ast_node *r, struct token *loc)
{
    struct type lt = {0};
    struct type rt = {0};

    if (!expr_type(l, &lt) || !expr_type(r, &rt)) {
        return make_binary(op, l, r, loc);
    }

    bool lp = type_is_pointer(&lt);
    bool rp = type_is_pointer(&rt);

    if (op == TOK_MINUS && lp && rp) {
        uint64_t         size = pointee_size(&lt, loc);
        struct ast_node *diff = ast_binary_init(TOK_MINUS, char_ptr(l, loc), char_ptr(r, loc), loc->line_no, loc->col_no);
        return size == 1 ? diff : ast_binary_init(TOK_SLASH, diff, int_lit(size, loc), loc->line_no, loc->col_no);
    }

    if (lp == rp || (!lp && op == TOK_MINUS)) {
        return make_binary(op, l, r, loc);
    }

    struct ast_node *p    = lp ? l : r;
    struct ast_node *i    = promote_bool(lp ? r : l, loc);
    struct type      pt   = lp ? lt : rt;
    uint64_t         size = pointee_size(&pt, loc);

    /* Pointer to bytes, but not array, which is scaled by
       code generator. */
    if (size == 1 && pt.dims_count == 0) {
        return make_binary(op, l, r, loc);
    }

    struct ast_node *off = size == 1 ? i : ast_binary_init(TOK_STAR, i, int_lit(size, loc), loc->line_no, loc->col_no);
    struct ast_node *sum = ast_binary_init(op, char_ptr(p, loc), off, loc->line_no, loc->col_no);

    type_decay(&pt);
    return cast_to_type(sum, &pt, loc);
}

/* ++p moves pointer by size of pointed object. */
static void set_unary_step(struct ast_node *unary, struct token *loc)
{
    struct ast_unary *u = unary->ast;
    struct type       t = {0};

    if ((u->op == TOK_INC || u->op == TOK_DEC) && expr_type(u->operand, &t) && t.ptr_depth > 0 && t.dims_count == 0) {
        u->step = (int64_t) pointee_size(&t, loc);
    }
}

static struct ast_node *parse_postfix()
{
    struct ast_node *expr = parse_primary();

    while (1) {
        struct token *t = peek_current();

        switch (t->type) {
        case TOK_OPEN_BOX_BRACKET:
            expr = parse_array_access(expr);
            break;
        case TOK_OPEN_PAREN:
            expr = parse_fn_call(expr);
            break;
        case TOK_DOT: {
            peek_next();
            struct token *field = require_token(TOK_SYMBOL);
            expr = member_access(expr, field, t);
            break;
        }
        case TOK_ARROW: {
            /* p->x is (*p).x */
            peek_next();
            struct token *field = require_token(TOK_SYMBOL);
            expr = member_access(deref(expr, t), field, t);
            break;
        }
        case TOK_INC:
        case TOK_DEC: /* Fall through. */
            peek_next();
            if (bitfield_of(expr)) {
                expr = bitfield_write(expr, t->type == TOK_INC ? TOK_PLUS_ASSIGN : TOK_MINUS_ASSIGN,
                                      int_lit(1, t), /*postfix=*/1, t);
                break;
            }
            expr = ast_unary_init(AST_POSTFIX_UNARY, t->type, expr, t->line_no, t->col_no);
            set_unary_step(expr, t);
            break;
        default:
            return expr;
        }
    }
}

/* Address of `operand`, operator `&`. */
static struct ast_node *address_of(struct ast_node *operand, struct token *t)
{
    struct type ot = {0};

    if (operand->type == AST_IMPLICIT_CAST) {
        struct ast_node *body = ((struct ast_implicit_cast *) operand->ast)->body;

        /* Function designators and arrays of structures are
           already converted to pointers, `&` keeps the value. */
        if (body->type == AST_SYMBOL && is_fn_pointer(operand)) {
            return operand;
        }
        if (body->type == AST_SYMBOL && expr_type(body, &ot) &&
            ot.dt == D_T_STRUCT && ot.ptr_depth == 0 && ot.dims_count > 0) {
            type_address_of_array(&ot);
            return cast_to_type(operand, &ot, t);
        }

        /* Address of array member or row is its value, which
           is pointer to the first element. */
        vector_foreach_back(array_values, i) {
            struct array_value *a = &vector_at(array_values, i);
            if (a->node != operand) {
                continue;
            }
            struct type row = {0};
            row_type_make(&row, &a->type);
            struct ast_node *addr = cast_to_type(operand, &row, t);
            type_free(&row);
            return addr;
        }
    }

    /* &*p is p, so are &p->x, &a[i] and &s.x. */
    if (operand->type == AST_PREFIX_UNARY && ((struct ast_unary *) operand->ast)->op == TOK_STAR) {
        struct ast_unary *u = operand->ast;
        struct ast_node  *p = u->operand;
        u->operand = NULL;
        ast_node_cleanup(operand);
        return p;
    }

    /* Structure object is array of bytes, its address is
       pointer to structure. */
    if (operand->type == AST_SYMBOL && expr_type(operand, &ot) &&
        ot.dt == D_T_STRUCT && ot.ptr_depth == 0) {
        ++ot.ptr_depth;
        return cast_to_type(operand, &ot, t);
    }

    struct ast_node *addr = ast_unary_init(AST_PREFIX_UNARY, TOK_BIT_AND, operand, t->line_no, t->col_no);

    if (operand->type == AST_SYMBOL && expr_type(operand, &ot) && ot.dims_count > 0) {
        type_address_of_array(&ot);
        return cast_to_type(addr, &ot, t);
    }
    return addr;
}

static struct ast_node *parse_unary()
{
    struct token *t = peek_current();

    switch (t->type) {
    case TOK_INC:
    case TOK_DEC: { /* Fall through. */
        peek_next();
        struct ast_node *operand = parse_unary();
        if (bitfield_of(operand)) {
            return bitfield_write(operand, t->type == TOK_INC ? TOK_PLUS_ASSIGN : TOK_MINUS_ASSIGN,
                                  int_lit(1, t), /*postfix=*/0, t);
        }
        struct ast_node *unary = ast_unary_init(AST_PREFIX_UNARY, t->type, operand, t->line_no, t->col_no);
        set_unary_step(unary, t);
        return unary;
    }
    case TOK_BIT_AND: /* Address operator `&`. */
        peek_next();
        return address_of(parse_cast(), t);
    case TOK_STAR: { /* Dereference operator `*`. */
        peek_next();
        struct ast_node *operand = parse_cast();
        /* Function designator `*fp` is converted back to pointer. */
        if (is_fn_pointer(operand)) {
            return operand;
        }
        /* `*array` is `array[0]`. */
        struct type at = {0};
        if (operand->type == AST_SYMBOL && expr_type(operand, &at) && at.dims_count > 0) {
            return make_subscript(operand, int_lit(0, t), t);
        }
        /* Array `*p`, where `p` points to array, is converted to
           pointer to its first element. */
        struct type ot = {0};
        if (expr_type(operand, &ot) && type_is_row(&ot)) {
            type_deref(&ot);
            return value_at(operand, &ot, t);
        }
        return ast_unary_init(AST_PREFIX_UNARY, t->type, operand, t->line_no, t->col_no);
    }
    case TOK_NOT:
    case TOK_TILDE: { /* Fall through. */
        peek_next();
        struct ast_node *operand = parse_cast();
        reject_vector(operand, t);
        return ast_unary_init(AST_PREFIX_UNARY, t->type, operand, t->line_no, t->col_no);
    }
    case TOK_PLUS: {
        peek_next();
        struct ast_node *operand = parse_cast();
        struct type      from    = {0};
        /* Integral promotion (C11, 6.5.3.3). */
        if (expr_type(operand, &from)) {
            struct type to = from;
            type_promote(&to);
            if (to.dt != from.dt) {
                return ast_implicit_cast_init(to.dt, operand, t->line_no, t->col_no);
            }
        }
        return operand;
    }
    case TOK_MINUS: {
        peek_next();
        struct ast_node *operand = parse_cast();
        reject_vector(operand, t);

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

    if (!tok_is(t, '(') || !is_decl_start(peek_ahead(1))) {
        return parse_unary();
    }

    struct type type = {0};

    require_char('(');
    parse_type_name(&type);
    require_char(')');

    /* Compound literal is unnamed object, declared before the
       statement (C11, 6.5.2.5). */
    if (is_char('{')) {
        char name[64];
        snprintf(name, sizeof (name), "__literal%u", ++tmp_idx);

        struct token loc = *t;
        loc.data = name;

        if (scope_depth == 0) {
            /* At file scope literal has static storage, it is
               defined before the declaration, which uses it. */
            struct ast_node *body = parse_static_init(&type);
            struct ast_node *decl = make_decl(&type, &loc, body, NULL, t->line_no, t->col_no);
            static_decl_extend(decl, &type);
            set_storage(decl, AST_STORAGE_STATIC);

            struct sym_attr attr = {0};
            uint64_t        size = 0;
            type_layout(&type, &loc, &size, &attr.type_align);
            if (attr.type_align == 0) {
                attr.type_align = 1;
            }
            sym_attr_put(name, &attr);
            vector_push_back(hoisted_protos, decl);
        } else {
            init_items_t items = {0};
            init_value(&type, 0, &items, NULL);
            init_reject_flexible(&type, &items, t);
            vector_push_back(pending, make_decl(&type, &loc, NULL, NULL, t->line_no, t->col_no));
            emit_local_init(&pending, name, &type, &items, t);
            vector_free(items);
        }

        ident_put_typed(name, IDENT_OBJECT, &type);
        type_free(&type);

        struct ast_node *lit = ast_sym_init(strdup(name), t->line_no, t->col_no);
        struct type      lt  = {0};
        /* Array is converted to pointer. */
        expr_type(lit, &lt);
        if (lt.dims_count > 0 && lt.dt == D_T_STRUCT) {
            type_decay(&lt);
            return cast_to_type(lit, &lt, t);
        }
        return lit;
    }

    struct ast_node *cast = make_cast(&type, parse_cast(), t);
    type_free(&type);
    return cast;
}

static struct ast_node *parse_multiplicative()
{
    struct ast_node *expr = parse_cast();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_STAR:
        case TOK_SLASH:
        case TOK_MOD:
            expr = make_binary(t->type, expr, parse_cast(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_additive()
{
    struct ast_node *expr = parse_multiplicative();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_PLUS:
        case TOK_MINUS:
            expr = make_additive(t->type, expr, parse_multiplicative(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_shift()
{
    struct ast_node *expr = parse_additive();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_SHL:
        case TOK_SHR:
            expr = make_binary(t->type, expr, parse_additive(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_relational()
{
    struct ast_node *expr = parse_shift();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_GT:
        case TOK_LT:
        case TOK_GE:
        case TOK_LE:
            expr = make_binary(t->type, expr, parse_shift(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_equality()
{
    struct ast_node *expr = parse_relational();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_EQ:
        case TOK_NEQ:
            expr = make_binary(t->type, expr, parse_relational(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_and()
{
    struct ast_node *expr = parse_equality();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_BIT_AND:
            expr = make_binary(t->type, expr, parse_equality(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_exclusive_or()
{
    struct ast_node *expr = parse_and();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_XOR:
            expr = make_binary(t->type, expr, parse_and(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_inclusive_or()
{
    struct ast_node *expr = parse_exclusive_or();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_BIT_OR:
            expr = make_binary(t->type, expr, parse_exclusive_or(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_logical_and()
{
    struct ast_node *expr = parse_inclusive_or();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_AND:
            expr = make_binary(t->type, expr, parse_inclusive_or(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static struct ast_node *parse_logical_or()
{
    struct ast_node *expr = parse_logical_and();

    while (1) {
        struct token *t = peek_next();
        switch (t->type) {
        case TOK_OR:
            expr = make_binary(t->type, expr, parse_logical_and(), t);
            continue;
        default:
            --tok_begin;
            break;
        }
        break;
    }
    return expr;
}

static bool is_zero_literal(struct ast_node *e)
{
    return e->type == AST_INT && ((struct ast_int *) e->ast)->value == 0;
}

/* Operands of conditional operator are converted to common
   type (C11, 6.5.15). */
/* Operand without value: `(e, 0)`, `(void) e` is `e`. */
static struct ast_node *void_operand(struct ast_node *e, struct token *loc)
{
    ast_array_t list = {0};

    if (e->type == AST_IMPLICIT_CAST) {
        struct ast_implicit_cast *c = e->ast;
        struct ast_node          *b = c->body;
        c->body = NULL;
        ast_node_cleanup(e);
        e = b;
    }

    vector_push_back(list, e);
    vector_push_back(list, int_lit(0, loc));

    struct ast_node *comma = ast_compound_init(list.count, list.data, loc->line_no, loc->col_no);
    ((struct ast_compound *) comma->ast)->is_comma = 1;
    return comma;
}

static bool is_void_expr(struct ast_node *e)
{
    struct type t = {0};
    return expr_type(e, &t) && t.dt == D_T_VOID && t.ptr_depth == 0 && !type_is_fn(&t);
}

static void balance_conditional(struct ast_node **lhs, struct ast_node **rhs, struct token *loc)
{
    struct type l = {0};
    struct type r = {0};

    /* Conditional without value: `c ? (void) 0 : f()`. Value 0
       is not used, but operands are computed as statements. */
    if (is_void_expr(*lhs) || is_void_expr(*rhs)) {
        *lhs = void_operand(*lhs, loc);
        *rhs = void_operand(*rhs, loc);
        return;
    }

    if (!expr_type(*lhs, &l) || !expr_type(*rhs, &r)) {
        return;
    }

    type_decay(&l);
    type_decay(&r);

    if (l.dims_count > 0 || r.dims_count > 0) {
        return;
    }

    /* Null pointer constant. */
    if (l.ptr_depth > 0 && r.ptr_depth == 0 && is_zero_literal(*rhs)) {
        *rhs = cast_to_type(*rhs, &l, loc);
        return;
    }
    if (r.ptr_depth > 0 && l.ptr_depth == 0 && is_zero_literal(*lhs)) {
        *lhs = cast_to_type(*lhs, &r, loc);
        return;
    }

    /* Pointers to different types, like `T *` and `void *`. */
    if (l.ptr_depth > 0 && r.ptr_depth > 0) {
        if (l.dt != r.dt || l.ptr_depth != r.ptr_depth) {
            if (l.dt == D_T_VOID && l.ptr_depth == 1) {
                *lhs = cast_to_type(*lhs, &r, loc);
            } else {
                *rhs = cast_to_type(*rhs, &l, loc);
            }
        }
        return;
    }

    /* Usual arithmetic conversions, roughly. */
    if (l.ptr_depth == 0 && r.ptr_depth == 0 && l.dt != r.dt &&
        data_type_is_integral(l.dt) && data_type_is_integral(r.dt)) {
        struct type common = data_type_size[r.dt] > data_type_size[l.dt] ? r : l;
        common.type_name = NULL;
        if (common.dt != l.dt) {
            *lhs = cast_to_type(*lhs, &common, loc);
        }
        if (common.dt != r.dt) {
            *rhs = cast_to_type(*rhs, &common, loc);
        }
    }
}

static struct ast_node *parse_conditional()
{
    struct ast_node *cond = parse_logical_or();
    struct token    *t    = peek_current();
    struct ast_node *lhs  = NULL;

    if (!accept(TOK_QUESTION_MARK)) {
        return cond;
    }

    /* GNU `a ?: b` is `a ? a : b`. */
    if (is_char(':')) {
        struct type ct = {0};
        if (cond->type != AST_SYMBOL) {
            /* Operand is computed once: (__condN = a) ? __condN : b. */
            char         name[64];
            struct token loc = *t;
            if (!expr_type(cond, &ct)) {
                weak_compile_error(t->line_no, t->col_no, "Cannot take type of expression");
            }
            type_decay(&ct);
            snprintf(name, sizeof (name), "__cond%u", ++tmp_idx);
            loc.data = name;
            vector_push_back(pending, make_decl(&ct, &loc, NULL, NULL, t->line_no, t->col_no));
            ident_put_typed(name, IDENT_OBJECT, &ct);
            cond = ast_binary_init(TOK_ASSIGN, sym(name, t), cond, t->line_no, t->col_no);
            lhs  = sym(name, t);
        } else {
            lhs = sym(((struct ast_sym *) cond->ast)->value, t);
        }
    } else {
        lhs = parse_expr();
    }
    require_char(':');
    struct ast_node *rhs = parse_conditional();
    struct type      st  = {0};

    /* Structure value is chosen by address:
       c ? a : b is *(struct s *) (c ? (char *) &a : (char *) &b). */
    if (expr_type(lhs, &st) && type_is_struct_object(&st)) {
        struct type ptr = {0};
        type_copy(&ptr, &st);
        ++ptr.ptr_depth;
        lhs = object_address(lhs, t);
        rhs = object_address(rhs, t);
        struct ast_node *c = ast_conditional_init(cond, lhs, rhs, t->line_no, t->col_no);
        struct ast_node *v = deref(cast_to_type(c, &ptr, t), t);
        type_free(&ptr);
        return v;
    }

    /* Arithmetic operands are converted to their common type
       (C11, 6.5.15). */
    lhs = float_operand(TOK_PLUS, lhs, rhs, t);
    rhs = float_operand(TOK_PLUS, rhs, lhs, t);
    balance_conditional(&lhs, &rhs, t);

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
/* `+=` is `+`, and so on. */
static enum token_type parse_assign_op(enum token_type op)
{
    switch (op) {
    case TOK_MUL_ASSIGN:     return TOK_STAR;
    case TOK_DIV_ASSIGN:     return TOK_SLASH;
    case TOK_MOD_ASSIGN:     return TOK_MOD;
    case TOK_PLUS_ASSIGN:    return TOK_PLUS;
    case TOK_MINUS_ASSIGN:   return TOK_MINUS;
    case TOK_SHL_ASSIGN:     return TOK_SHL;
    case TOK_SHR_ASSIGN:     return TOK_SHR;
    case TOK_BIT_AND_ASSIGN: return TOK_BIT_AND;
    case TOK_BIT_OR_ASSIGN:  return TOK_BIT_OR;
    case TOK_XOR_ASSIGN:     return TOK_XOR;
    default:                 return op;
    }
}

static bool type_is_bool(struct type *t)
{
    return t->dt == D_T_BOOL && t->ptr_depth == 0 && t->dims_count == 0;
}

/* Value converted to `bool` is 0 or 1 (C11, 6.3.1.2): `!!e`. */
static struct ast_node *to_bool(struct ast_node *e)
{
    struct type t = {0};

    if (e->type == AST_BOOL) {
        return e;
    }
    if (e->type == AST_INT && (((struct ast_int *) e->ast)->value == 0 || ((struct ast_int *) e->ast)->value == 1)) {
        return e;
    }
    if (e->type == AST_PREFIX_UNARY && ((struct ast_unary *) e->ast)->op == TOK_NOT) {
        return e;
    }
    if (e->type == AST_BINARY) {
        switch (((struct ast_binary *) e->ast)->op) {
        case TOK_LT:
        case TOK_GT:
        case TOK_LE:
        case TOK_GE:
        case TOK_EQ:
        case TOK_NEQ:
        case TOK_AND:
        case TOK_OR:
            return e;
        default:
            break;
        }
    }
    if (expr_type(e, &t) && type_is_bool(&t)) {
        return e;
    }

    struct ast_node *not = ast_unary_init(AST_PREFIX_UNARY, TOK_NOT, e, e->line_no, e->col_no);
    return ast_unary_init(AST_PREFIX_UNARY, TOK_NOT, not, e->line_no, e->col_no);
}

static bool type_is_arith(struct type *t)
{
    return t->ptr_depth == 0 && t->dims_count == 0 &&
           (data_type_is_integral(t->dt) || data_type_is_float(t->dt));
}

/* Value is converted to type of object it is assigned to
   (C11, 6.5.16.1): arithmetic types are converted to each
   other, conversion to `bool` makes 0 or 1. Integer literals
   are converted by semantic analysis. */
static struct ast_node *convert_to(struct ast_node *e, struct type *to, struct token *loc)
{
    struct type from = {0};

    if (type_is_bool(to)) {
        return to_bool(e);
    }

    /* Multidimensional array is pointer to its first row. */
    if (type_is_row(to) && expr_type(e, &from) && from.dims_count > 1) {
        return cast_to_type(e, to, loc);
    }

    if (!type_is_arith(to) || !expr_type(e, &from) ||
        !(type_is_arith(&from) || type_is_bool(&from)) || from.dt == to->dt) {
        return e;
    }

    if (e->type == AST_INT || e->type == AST_CHAR) {
        return e;
    }

    struct type t = *to;
    t.type_name = NULL;
    return cast_to_type(e, &t, loc);
}

/* The last assignment of structure, statement made by make_copy(). */
static struct ast_node *struct_assign;

/* Structure at `dst` (char *) is assigned to value of `rhs`:

     a = b = c;

   is

     { char *d1 = &a; { char *d2 = &b; copy(d2, &c); copy(d1, d2); } } */
static struct ast_node *make_struct_assign(struct ast_node *dst, struct ast_node *rhs, uint64_t size, struct token *t)
{
    if (rhs != struct_assign || rhs->type != AST_COMPOUND_STMT) {
        struct_assign = make_copy(dst, object_address(rhs, t), size, t);
        return struct_assign;
    }

    struct type cp = { .dt = D_T_CHAR, .ptr_depth = 1 };
    char        name[64];

    snprintf(name, sizeof (name), "__assign%u", ++tmp_idx);

    /* The first statement declares address of assigned object. */
    struct ast_compound *inner = rhs->ast;
    struct ast_var_decl *from  = inner->stmts[0]->ast;
    struct ast_node     *copy  = make_copy(sym(name, t), sym(from->name, t), size, t);

    inner->stmts = weak_realloc(inner->stmts, (inner->size + 1) * sizeof (struct ast_node *));
    inner->stmts[inner->size++] = copy;

    ast_array_t stmts = {0};
    vector_push_back(stmts, make_var(name, &cp, dst, t));
    vector_push_back(stmts, rhs);
    struct_assign = ast_compound_init(stmts.count, stmts.data, t->line_no, t->col_no);
    return struct_assign;
}

static struct ast_node *parse_assignment()
{
    struct ast_node *expr = parse_conditional();
    struct token    *t    = peek_current();

    if (!is_assign_op(t->type)) {
        return expr;
    }

    peek_next();
    struct ast_node *rhs = parse_assignment();
    struct type      lt  = {0};

    if (t->type != TOK_ASSIGN) {
        reject_vector(expr, t);
        reject_vector(rhs, t);
    }

    if (bitfield_of(expr)) {
        return bitfield_write(expr, t->type, rhs, /*postfix=*/0, t);
    }

    /* Integer `x op= y` with floating point `y` is computed in
       floating point: x = (T) (x op y) (C11, 6.5.16.2). */
    struct type rt = {0};
    if (t->type != TOK_ASSIGN && expr_type(expr, &lt) && type_is_arith(&lt) && !data_type_is_float(lt.dt) &&
        expr_type(rhs, &rt) && type_is_arith(&rt) && data_type_is_float(rt.dt)) {
        if (expr->type != AST_SYMBOL) {
            parse_error_unsupported(t, "Compound assignment of floating point value to integer, which is not a variable");
        }
        struct type      to  = lt;
        struct ast_node *cur = sym(((struct ast_sym *) expr->ast)->value, t);
        struct ast_node *val = make_binary(parse_assign_op(t->type), cur, rhs, t);
        to.type_name = NULL;
        return ast_binary_init(TOK_ASSIGN, expr, cast_to_type(val, &to, t), t->line_no, t->col_no);
    }

    if (expr_type(expr, &lt) && (type_is_bool(&lt) || type_is_arith(&lt) || t->type == TOK_ASSIGN)) {
        /* `b |= x` keeps `b` 0 or 1, other compound assignments
           to `bool` are computed in `int`. */
        bool bool_op = t->type == TOK_ASSIGN || t->type == TOK_BIT_OR_ASSIGN ||
                       t->type == TOK_BIT_AND_ASSIGN || t->type == TOK_XOR_ASSIGN;
        if (!type_is_bool(&lt) || bool_op) {
            rhs = convert_to(rhs, &lt, t);
        }
    }

    /* Structure is copied by bytes. Value of such assignment
       is not used, it is a statement. */
    if (t->type == TOK_ASSIGN && expr_type(expr, &lt) && type_is_struct_object(&lt)) {
        uint64_t size = type_size(&lt, t);
        return make_struct_assign(object_address(expr, t), rhs, size, t);
    }

    /* p += i moves pointer by i objects. */
    if ((t->type == TOK_PLUS_ASSIGN || t->type == TOK_MINUS_ASSIGN) &&
        expr_type(expr, &lt) && lt.ptr_depth > 0 && lt.dims_count == 0) {
        uint64_t size = pointee_size(&lt, t);
        rhs = promote_bool(rhs, t);
        if (size != 1) {
            rhs = ast_binary_init(TOK_STAR, rhs, int_lit(size, t), t->line_no, t->col_no);
        }
    }

    return ast_binary_init(t->type, expr, rhs, t->line_no, t->col_no);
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
    uint64_t      mark  = cleanups.count;

    scope_start();
    while (!is_char('}')) {
        if (is(TOK_EOF)) {
            require_char('}');
        }
        parse_stmt(&stmts);
    }
    cleanup_scope_end(&stmts, mark, peek_current());
    scope_end();

    require_char('}');

    return make_compound(&stmts, start);
}

/* Body of selection and iteration statements is
   always represented as compound statement. */
static struct ast_node *parse_body()
{
    struct token *start = peek_current();

    if (tok_is(start, '{')) {
        return parse_compound();
    }

    if (is_decl_start(start)) {
        weak_compile_error(start->line_no, start->col_no, "Declaration is not a statement");
    }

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

    if (accept(TOK_ELSE)) {
        else_body = parse_body();
    }

    return ast_if_init(cond, then_body, else_body, start->line_no, start->col_no);
}

static void parse_stmt_inner(ast_array_t *out);

/* Label of switch: `case` (with value) or `default`. */
struct case_label {
    struct token    *start;
    struct ast_node *value;
    /** Statements up to the next label, only for labels
        at the top level of switch body. */
    ast_array_t      body;
    /** Label of lowered switch, see lower_switch(). */
    char             name[64];
    /** Label is inside nested statement, like
        `case 1: { ... case 2: ... }`. */
    bool             nested;
};

struct switch_ctx {
    uint32_t           idx;
    /** Promoted type of controlling expression, case values
        are converted to it. */
    enum data_type     dt;
    vector_t(int64_t)  values;
    bool               has_default;
    /** Labels in order of appearance. */
    vector_t(struct case_label) labels;
    /** Some label is inside nested statement. */
    bool               nested;
    /** Statements before the first label, control gets there only
        by `goto`. */
    ast_array_t        entry;
    /** `break` statements of this switch, which are not
        inside loops or other switches. */
    ast_array_t        breaks;
};

/* Switches being parsed, the last one is innermost. */
static vector_t(struct switch_ctx *) switches;
/* Innermost statements, which `break` exits: switch, or
   NULL for loop. */
static vector_t(struct switch_ctx *) breakables;
static uint32_t                      switch_idx;

/* Values of `case` label, `case` is consumed. GNU case range
   `case lo ... hi:` is labels lo, lo + 1, ..., hi. */
static uint64_t parse_case_values(struct switch_ctx *sw, struct token *t, int64_t *first, int64_t *last)
{
    *first = int_convert(parse_const_expr(), sw->dt);
    *last  = *first;

    if (accept(TOK_ELLIPSIS)) {
        *last = int_convert(parse_const_expr(), sw->dt);
        bool empty = data_type_is_unsigned(sw->dt)
            ? (uint64_t) *last < (uint64_t) *first
            : *last < *first;
        if (empty) {
            weak_compile_error(t->line_no, t->col_no, "Empty case range");
        }
        if ((uint64_t) *last - (uint64_t) *first > 1024) {
            parse_error_unsupported(t, "Case ranges of more than 1024 values");
        }
    }

    /* Counted loop: `*last` may be the maximal value of type. */
    uint64_t count = (uint64_t) *last - (uint64_t) *first + 1;

    for (uint64_t n = 0; n < count; ++n) {
        int64_t c = (int64_t) ((uint64_t) *first + n);
        vector_foreach(sw->values, i) {
            if (vector_at(sw->values, i) == c) {
                weak_compile_error(t->line_no, t->col_no, "Duplicate case value %lu", c);
            }
        }
        vector_push_back(sw->values, c);
    }

    return count;
}

/* Labels of `case`/`default` at `t`. They are added to switch,
   the last one is returned. */
static struct case_label *parse_case_label(struct switch_ctx *sw, bool nested)
{
    struct token *t     = peek_next();
    struct token *v_tok = peek_current();
    int64_t       first = 0;
    int64_t       last  = 0;
    uint64_t      count = 0;

    if (t->type == TOK_DEFAULT) {
        if (sw->has_default) {
            weak_compile_error(t->line_no, t->col_no, "Multiple default labels in one switch");
        }
        sw->has_default = 1;
    } else {
        count = parse_case_values(sw, t, &first, &last);
    }
    require_char(':');

    /* Labels before the last one of case range have empty body. */
    uint64_t n = 0;
    do {
        struct case_label label = {0};
        label.start  = t;
        label.nested = nested;

        if (n < count) {
            int64_t c = (int64_t) ((uint64_t) first + n);
            label.value = ast_int_init(c, v_tok->line_no, v_tok->col_no);
            /* Literal is `int`, other types are casts of it. */
            if (sw->dt != D_T_INT) {
                label.value = ast_implicit_cast_init(sw->dt, label.value, v_tok->line_no, v_tok->col_no);
            }
        }

        snprintf(label.name, sizeof (label.name), "__switch%u_%lu",
                 sw->idx, sw->labels.count);
        vector_push_back(sw->labels, label);
    } while (++n < count);

    return &vector_back(sw->labels);
}

/* `case`/`default` label inside nested statement of switch body,
   like `case 1: { ... case 2: ... }` (Duff's device). Switch is
   lowered to `goto` statements, see lower_switch(). */
static void parse_nested_case(ast_array_t *out)
{
    struct switch_ctx *sw    = vector_back(switches);
    uint64_t           first = sw->labels.count;

    parse_case_label(sw, /*nested=*/1);
    sw->nested = 1;

    for (uint64_t i = first; i < sw->labels.count; ++i) {
        struct case_label *l = &vector_at(sw->labels, i);
        vector_push_back(*out, ast_label_init(strdup(l->name), l->start->line_no, l->start->col_no));
    }

    /* Label at the end of block. */
    if (!is_char('}')) {
        parse_stmt_inner(out);
    }
}

/* Switch with labels inside nested statements:

     {
         T __switchN = cond;
         if (__switchN == v1) goto __switchN_1;
         ...
         goto <default label or end>;
         __switchN_1: ...
         __switchN_end: ;
     }

   `break` of switch becomes `goto __switchN_end`. */
static struct ast_node *lower_switch(struct switch_ctx *sw, struct ast_node *cond, struct token *start)
{
    ast_array_t  stmts = {0};
    struct type  ct    = {0};
    char         tmp[64];
    char         end[64];
    const char  *dflt  = NULL;

    snprintf(tmp, sizeof (tmp), "__switch%u", sw->idx);
    snprintf(end, sizeof (end), "__switch%u_end", sw->idx);

    if (!expr_type(cond, &ct)) {
        ct.dt = D_T_INT;
    }
    type_promote(&ct);
    vector_push_back(stmts, make_var(tmp, &ct, cond, start));

    vector_foreach(sw->labels, i) {
        struct case_label *l = &vector_at(sw->labels, i);
        if (!l->value) {
            dflt = l->name;
            continue;
        }
        struct ast_node **then = weak_calloc(1, sizeof (struct ast_node *));
        then[0] = ast_goto_init(strdup(l->name), l->start->line_no, l->start->col_no);
        vector_push_back(stmts, ast_if_init(
            ast_binary_init(TOK_EQ, sym(tmp, start), l->value, l->start->line_no, l->start->col_no),
            ast_compound_init(1, then, l->start->line_no, l->start->col_no),
            NULL,
            l->start->line_no,
            l->start->col_no
        ));
        l->value = NULL;
    }
    vector_push_back(stmts, ast_goto_init(strdup(dflt ? dflt : end), start->line_no, start->col_no));

    vector_foreach(sw->entry, i) {
        vector_push_back(stmts, vector_at(sw->entry, i));
    }
    vector_free(sw->entry);

    /* Labels at top level with their statements. */
    vector_foreach(sw->labels, i) {
        struct case_label *l = &vector_at(sw->labels, i);
        if (l->nested) {
            continue;
        }
        vector_push_back(stmts, ast_label_init(strdup(l->name), l->start->line_no, l->start->col_no));
        vector_foreach(l->body, j) {
            vector_push_back(stmts, vector_at(l->body, j));
        }
        vector_free(l->body);
    }
    vector_push_back(stmts, ast_label_init(strdup(end), start->line_no, start->col_no));

    /* break; is goto __switchN_end; */
    vector_foreach(sw->breaks, i) {
        struct ast_node *b = vector_at(sw->breaks, i);
        struct ast_node *g = ast_goto_init(strdup(end), b->line_no, b->col_no);
        ast_break_cleanup(b->ast);
        b->type = AST_GOTO_STMT;
        b->ast  = g->ast;
        weak_free(g);
    }

    return make_compound(&stmts, start);
}

/* Switch statement (C11, 6.8.4.2). */
static struct ast_node *parse_switch()
{
    struct token      *start = require_token(TOK_SWITCH);
    struct switch_ctx  sw    = {0};

    require_char('(');
    struct ast_node *cond = parse_expr();
    require_char(')');

    struct type ct = {0};
    if (!expr_type(cond, &ct) || ct.ptr_depth > 0 || ct.dims_count > 0 ||
        !(data_type_is_integral(ct.dt) || ct.dt == D_T_BOOL)) {
        ct.dt = D_T_INT;
    } else {
        type_promote(&ct);
    }
    sw.dt = ct.dt;

    if (!is_char('{')) {
        parse_error_unsupported(peek_current(), "Switch statements without compound body");
    }

    struct token *body_start = require_char('{');

    sw.idx = ++switch_idx;
    vector_push_back(switches, &sw);
    vector_push_back(breakables, &sw);
    vector_push_back(break_marks, cleanups.count);
    uint64_t mark = cleanups.count;
    ++switch_depth;
    scope_start();

    /* Index of label, which gets top level statements. */
    int64_t     cur = -1;
    /* Declarations before the first label, like lemon parser's
       `switch (rule) { YYMINORTYPE m; case 0: ... }`. */
    ast_array_t pre = {0};

    while (!is_char('}')) {
        struct token *t = peek_current();

        if (t->type == TOK_CASE || t->type == TOK_DEFAULT) {
            parse_case_label(&sw, /*nested=*/0);
            cur = (int64_t) sw.labels.count - 1;
            continue;
        }

        if (t->type == TOK_EOF) {
            require_char('}');
        }

        /* Label, which `goto` goes to. Everything after it is
           executed. */
        if (cur < 0 && (sw.entry.count > 0 || (t->type == TOK_SYMBOL && tok_is(peek_ahead(1), ':')))) {
            sw.nested = 1;
            ast_array_t entry = sw.entry;
            sw.entry = (ast_array_t) {0};
            parse_stmt(&entry);
            sw.entry = entry;
            continue;
        }

        if (cur < 0) {
            uint64_t from = pre.count;
            parse_stmt(&pre);
            for (uint64_t i = from; i < pre.count; ++i) {
                struct ast_node *d = vector_at(pre, i);
                /* Control goes to labels, initializer is never
                   evaluated. */
                switch (d->type) {
                case AST_VAR_DECL: {
                    struct ast_var_decl *decl = d->ast;
                    if (decl->body) {
                        decl->body = NULL;
                    }
                    break;
                }
                case AST_ARRAY_DECL:
                case AST_STRUCT_DECL:
                    break;
                default:
                    parse_error_unsupported(t, "Statements before the first case label");
                }
            }
            continue;
        }

        /* Labels of nested statements are added, label is found
           by index. */
        ast_array_t body = vector_at(sw.labels, cur).body;
        vector_at(sw.labels, cur).body = (ast_array_t) {0};
        parse_stmt(&body);
        vector_at(sw.labels, cur).body = body;
    }

    if (cleanups.count > mark) {
        parse_error_unsupported(start, "Variables with cleanup and variable length arrays directly in switch body");
    }
    scope_end();
    --switch_depth;
    vector_pop_back(break_marks);
    vector_erase(breakables, breakables.count - 1);
    vector_erase(switches, switches.count - 1);

    require_char('}');
    vector_free(sw.values);

    struct ast_node *result = NULL;

    if (sw.nested) {
        result = lower_switch(&sw, cond, start);
    } else {
        ast_array_t cases = {0};
        vector_foreach(sw.labels, i) {
            struct case_label *l = &vector_at(sw.labels, i);
            vector_push_back(cases, ast_case_init(
                l->value,
                make_compound(&l->body, l->start),
                l->start->line_no,
                l->start->col_no
            ));
        }
        result = ast_switch_init(
            cond,
            make_compound(&cases, body_start),
            start->line_no,
            start->col_no
        );
    }

    vector_free(sw.labels);
    vector_free(sw.breaks);

    /* Declarations are visible in the whole switch body. */
    if (pre.count > 0) {
        vector_push_back(pre, result);
        return make_compound(&pre, start);
    }
    return result;
}

static struct ast_node *parse_loop_body()
{
    ++loops_depth;
    vector_push_back(breakables, NULL);
    vector_push_back(break_marks, cleanups.count);
    vector_push_back(continue_marks, cleanups.count);
    struct ast_node *body = parse_body();
    vector_pop_back(continue_marks);
    vector_pop_back(break_marks);
    vector_erase(breakables, breakables.count - 1);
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
    uint64_t         mark      = cleanups.count;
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

    if (!is_char(';')) {
        cond = parse_expr();
    }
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

    /* Declaration with cleanup is always out of the loop, as it
       is followed by hidden one. */
    if (cleanups.count > mark) {
        vector_push_back(decls, loop);
        cleanup_scope_end(&decls, mark, start);
        return make_compound(&decls, start);
    }

    if (decls.count == 0) {
        return loop;
    }

    vector_push_back(decls, loop);
    return make_compound(&decls, start);
}

static struct ast_node *parse_return()
{
    struct token    *start = require_token(TOK_RETURN);
    struct ast_node *body  = NULL;

    if (!is_char(';')) {
        body = parse_expr();
    }

    require_char(';');

    /* Structure is copied to object of caller. */
    if (body && cur_sret.dt == D_T_STRUCT) {
        ast_array_t stmts = {0};
        vector_push_back(stmts, make_copy(
            char_ptr(sym("__return", start), start),
            object_address(body, start),
            type_size(&cur_sret, start),
            start
        ));
        cleanup_calls(&stmts, 0, start);
        vector_push_back(stmts, ast_ret_init(sym("__return", start), start->line_no, start->col_no));
        return ast_compound_init(stmts.count, stmts.data, start->line_no, start->col_no);
    }

    /* `return f();` in function returning void is `f(); return;`. */
    if (body && cur_fn_ret.dt == D_T_VOID && cur_fn_ret.ptr_depth == 0 && is_void_expr(body)) {
        ast_array_t stmts = {0};
        vector_push_back(stmts, body);
        cleanup_calls(&stmts, 0, start);
        vector_push_back(stmts, ast_ret_init(NULL, start->line_no, start->col_no));
        return ast_compound_init(stmts.count, stmts.data, start->line_no, start->col_no);
    }

    if (body) {
        body = convert_to(body, &cur_fn_ret, start);
    }

    /* Value is computed before cleanup:
       { T __ret = value; fn(__cleanupN); return __ret; } */
    if (cleanups.count > 0) {
        ast_array_t stmts = {0};
        int64_t     v     = 0;
        if (body && !const_eval(body, &v)) {
            char         name[64];
            struct token loc = *start;
            snprintf(name, sizeof (name), "__ret%u", ++tmp_idx);
            loc.data = name;
            vector_push_back(stmts, make_decl(&cur_fn_ret, &loc, body, NULL, start->line_no, start->col_no));
            body = sym(name, start);
        }
        cleanup_calls(&stmts, 0, start);
        vector_push_back(stmts, ast_ret_init(body, start->line_no, start->col_no));
        return make_compound(&stmts, start);
    }

    return ast_ret_init(body, start->line_no, start->col_no);
}

/* Declarations of compound literals go before the statement. */
static void parse_stmt(ast_array_t *out)
{
    /* Nodes of previous statements may be freed and reused. */
    vector_clear(array_values);
    vector_clear(bitfield_values);

    uint64_t before = out->count;
    uint64_t mark   = pending.count;

    parse_stmt_inner(out);

    uint64_t n = pending.count - mark;
    if (n == 0) {
        return;
    }

    for (uint64_t i = 0; i < n; ++i) {
        vector_push_back(*out, NULL);
    }
    memmove(out->data + before + n, out->data + before, (out->count - before - n) * sizeof (struct ast_node *));
    memcpy(out->data + before, pending.data + mark, n * sizeof (struct ast_node *));
    pending.count = mark;
}

/* Expression may be value of statement expression. */
static bool is_value_node(struct ast_node *ast)
{
    switch (ast->type) {
    case AST_CHAR:
    case AST_INT:
    case AST_FLOAT:
    case AST_STRING:
    case AST_BOOL:
    case AST_SYMBOL:
    case AST_BINARY:
    case AST_PREFIX_UNARY:
    case AST_POSTFIX_UNARY:
    case AST_ARRAY_ACCESS:
    case AST_MEMBER:
    case AST_CONDITIONAL:
    case AST_FUNCTION_CALL:
    case AST_IMPLICIT_CAST:
        return 1;
    case AST_COMPOUND_STMT:
        return ((struct ast_compound *) ast->ast)->is_comma;
    default:
        return 0;
    }
}

/* GNU statement expression `({ stmts; value; })`, `(` is consumed.
   It is comma expression of statements, value of the last one is
   stored to temporary declared before current statement:

     __stmt_exprN = value, __stmt_exprN

   Value can be local of statement expression, which is not
   visible outside, so its type is known only inside. */
static struct ast_node *parse_stmt_expr(struct token *t)
{
    ast_array_t   stmts     = {0};
    struct type   vt        = {0};
    bool          has_value = 0;
    char          name[64];

    /* Statements inside forget values of current statement. */
    uint64_t               arrays_n    = array_values.count;
    uint64_t               bitfields_n = bitfield_values.count;
    struct array_value    *arrays      = weak_calloc(arrays_n + 1, sizeof (*arrays));
    struct bitfield_value *bitfields   = weak_calloc(bitfields_n + 1, sizeof (*bitfields));
    if (arrays_n) {
        memcpy(arrays, array_values.data, arrays_n * sizeof (*arrays));
    }
    if (bitfields_n) {
        memcpy(bitfields, bitfield_values.data, bitfields_n * sizeof (*bitfields));
    }

    struct token *start = require_char('{');
    uint64_t      mark  = cleanups.count;

    scope_start();
    while (!is_char('}')) {
        if (is(TOK_EOF)) {
            require_char('}');
        }
        parse_stmt(&stmts);
    }

    if (stmts.count > 0 && is_value_node(vector_back(stmts)) &&
        expr_type(vector_back(stmts), &vt) &&
        !(vt.dt == D_T_VOID && vt.ptr_depth == 0)) {
        type_decay(&vt);
        if (vt.dt == D_T_STRUCT && vt.ptr_depth == 0) {
            parse_error_unsupported(t, "Statement expressions of structure type");
        }
        /* Name is owned by declaration, which may be of this scope. */
        vt.type_name = vt.type_name ? strdup(vt.type_name) : NULL;
        has_value = 1;
        snprintf(name, sizeof (name), "__stmt_expr%u", ++tmp_idx);
        vector_back(stmts) = ast_binary_init(
            TOK_ASSIGN,
            ast_sym_init(strdup(name), t->line_no, t->col_no),
            vector_back(stmts),
            t->line_no,
            t->col_no
        );
    }
    cleanup_scope_end(&stmts, mark, peek_current());
    scope_end();
    require_char('}');

    vector_clear(array_values);
    vector_clear(bitfield_values);
    for (uint64_t i = 0; i < arrays_n; ++i) {
        vector_push_back(array_values, arrays[i]);
    }
    for (uint64_t i = 0; i < bitfields_n; ++i) {
        vector_push_back(bitfield_values, bitfields[i]);
    }
    weak_free(arrays);
    weak_free(bitfields);

    if (!has_value) {
        return make_compound(&stmts, start);
    }

    struct token loc = *t;
    loc.data = name;

    struct ast_node *decl = make_decl(&vt, &loc, NULL, NULL, t->line_no, t->col_no);
    /* Temporary is read by expression, which uses the value. */
    decl->attr_unused = 1;
    vector_push_back(pending, decl);
    ident_put_typed(name, IDENT_OBJECT, &vt);
    type_free(&vt);

    vector_push_back(stmts, ast_sym_init(strdup(name), t->line_no, t->col_no));
    struct ast_node *comma = make_compound(&stmts, start);
    ((struct ast_compound *) comma->ast)->is_comma = 1;
    return comma;
}

/* Operands of GNU asm statement: `[name] "constraint" (expr), ...`.
   Expressions are added to `exprs`. */
/* Template of any length, freed by caller. */
static char *parse_asm_template()
{
    char  *text = weak_calloc(1, 1);
    size_t len  = 0;

    while (is(TOK_STRING_LITERAL)) {
        struct token *t = peek_next();
        text = weak_realloc(text, len + strlen(t->data) + 1);
        memset(text + len, 0, strlen(t->data) + 1);
        unescape(t, text + len);
        len += strlen(text + len);
    }
    return text;
}

/* String literal `t` with decoded escapes is appended to `dst`. */
static void asm_string_append(char *dst, size_t cap, struct token *t)
{
    char *buf = weak_calloc(strlen(t->data) + 1, 1);
    unescape(t, buf);
    strncat(dst, buf, cap - strlen(dst) - 1);
    weak_free(buf);
}

/* Operand of asm statement with its expression. */
struct asm_parsed {
    struct asm_operand op;
    struct ast_node   *expr;
};

typedef vector_t(struct asm_parsed) asm_parsed_t;
/* Labels of `asm goto`. */
typedef vector_t(struct token *) asm_labels_t;

static uint32_t    asm_idx;

static void parse_asm_operands(asm_parsed_t *ops, bool output)
{
    if (is_char(':') || is_char(')'))
        return;
    do {
        struct asm_parsed p = {0};

        p.op.output = output;
        if (accept_char('[')) {
            snprintf(p.op.name, sizeof (p.op.name), "%s", require_token(TOK_SYMBOL)->data);
            require_char(']');
        }
        while (is(TOK_STRING_LITERAL)) {
            asm_string_append(p.op.constraint, sizeof (p.op.constraint), peek_next());
        }
        require_char('(');
        p.expr = parse_expr();
        require_char(')');
        vector_push_back(*ops, p);
    } while (accept(TOK_COMMA));
}

/* Template of asm statement, which has known meaning, without
   spaces and with `%%` as `%`. */
enum asm_kind {
    ASM_UNKNOWN,
    /** Compiler barrier, or hint like `pause`: nothing to do,
        since memory accesses are not reordered. */
    ASM_NOP,
    /** Memory fence: call of atomic_thread_fence(seq_cst) of
        libatomic. */
    ASM_FENCE,
};

static enum asm_kind asm_template_kind(const char *text)
{
    char norm[256] = {0};
    size_t n = 0;

    for (const char *c = text; *c && n + 1 < sizeof (norm); ++c) {
        if (*c == ' ' || *c == '\t' || *c == '\n' || *c == ';') {
            continue;
        }
        if (c[0] == '%' && c[1] == '%') {
            ++c;
        }
        norm[n++] = *c;
    }

    static const char *nops[] = { "", "pause", "repnop", "nop" };
    static const char *fences[] = {
        "mfence", "lfence", "sfence",
        "lockorq$0,(%rsp)", "lockorl$0,(%rsp)", "lockorl$0,(%esp)",
        "lockaddq$0,(%rsp)", "lockaddl$0,(%rsp)", "lockaddl$0,(%esp)",
    };

    for (size_t i = 0; i < sizeof (nops) / sizeof (*nops); ++i) {
        if (!strcmp(norm, nops[i])) {
            return ASM_NOP;
        }
    }
    for (size_t i = 0; i < sizeof (fences) / sizeof (*fences); ++i) {
        if (!strcmp(norm, fences[i])) {
            return ASM_FENCE;
        }
    }
    return ASM_UNKNOWN;
}

/* GNU asm statement:

     asm [volatile] [inline] [goto] (template
         [: outputs [: inputs [: clobbers [: labels]]]]);

   Machine code is emitted directly, without assembler, so only
   templates of known meaning are supported (see asm_template_kind()).
   Empty template is compiler barrier, like
   `asm volatile ("" : : : "memory")`, which does nothing, since
   memory accesses are not reordered. Input operands are evaluated,
   output operands keep their values. */
/* Asm statement, which template has no known meaning, is a call
   of function, which is assembled from it (see asm.h):

     char __asm_slotsN[8 * operands];
     char *__asm_pN = __asm_slotsN;
     *(unsigned long *) (__asm_pN + 0) = (unsigned long) &output;
     *(unsigned long *) (__asm_pN + 8) = (unsigned long) input;
     __fcc_asm_<unit>_<N>(__asm_pN);

   Function returns number of label of `asm goto`, which template
   jumped to, or 0:

     int __asm_rN = __fcc_asm_<unit>_<N>(__asm_pN);
     if (__asm_rN == 1) goto label; */
static struct ast_node *make_goto(struct token *label, struct token *t);

static void emit_asm_call(
    ast_array_t  *out,
    struct token *t,
    const char   *templ,
    asm_parsed_t *ops,
    const char   *clobbers,
    asm_labels_t *labels
) {
    struct asm_operand *raw  = weak_calloc(ops->count + 1, sizeof (struct asm_operand));
    char                name[96];
    char                slots[64];
    char                ptr[64];
    char                err[256] = {0};

    snprintf(name, sizeof (name), "__fcc_asm_%08x_%u",
             crc32_string(lexed_file ? lexed_file : "") ^ (uint32_t) getpid() ^ (uint32_t) time(NULL),
             ++asm_idx);

    vector_foreach(*ops, i) {
        struct asm_parsed *p  = &vector_at(*ops, i);
        struct type        et = {0};
        int64_t            v  = 0;

        raw[i] = p->op;
        raw[i].size = expr_type(p->expr, &et) ? (uint64_t) type_size(&et, t) : 8;
        if (raw[i].size == 0 ||
            (raw[i].size > 8 && asm_operand_kind_at(raw, i, 0) != ASM_OPERAND_SSE)) {
            raw[i].size = 8;
        }
        if (!p->op.output && const_eval(p->expr, &v)) {
            raw[i].imm = v;
        }
    }

    const char **label_names = weak_calloc(labels->count + 1, sizeof (char *));
    vector_foreach(*labels, i) {
        label_names[i] = vector_at(*labels, i)->data;
    }
    if (!asm_thunk_add(name, templ, raw, ops->count, clobbers, label_names, labels->count, err, sizeof (err)))
        weak_compile_error(t->line_no, t->col_no, "Inline assembly `%s`: %s", templ, err);

    snprintf(slots, sizeof (slots), "__asm_slots%u", ++tmp_idx);
    snprintf(ptr, sizeof (ptr), "__asm_p%u", tmp_idx);

    struct type bytes = { .dt = D_T_CHAR, .dims_count = 1 };
    struct type cp    = { .dt = D_T_CHAR, .ptr_depth = 1 };
    struct type ul    = { .dt = D_T_ULONG };

    bytes.dims[0] = (int32_t) (ops->count > 0 ? ops->count * 8 : 8);
    vector_push_back(*out, make_var(slots, &bytes, NULL, t));
    ident_put_typed(slots, IDENT_OBJECT, &bytes);
    vector_push_back(*out, make_var(ptr, &cp, char_ptr(sym(slots, t), t), t));
    ident_put_typed(ptr, IDENT_OBJECT, &cp);

    vector_foreach(*ops, i) {
        struct asm_parsed    *p    = &vector_at(*ops, i);
        int64_t               v    = 0;
        enum asm_operand_kind kind = p->op.output
            ? ASM_OPERAND_MEM
            : asm_operand_kind_at(raw, i, const_eval(p->expr, &v));
        struct ast_node      *value = NULL;
        struct ast_node      *slot  = NULL;
        struct type           et    = {0};

        switch (kind) {
        case ASM_OPERAND_IMM:
            ast_node_cleanup(p->expr);
            continue;
        case ASM_OPERAND_FLAG:
        case ASM_OPERAND_MEM: /* Fall through. */
            /* Output, or memory operand: its address. */
            value = cast_to_type(address_of(p->expr, t), &ul, t);
            break;
        case ASM_OPERAND_REG:
            value = cast_to_type(p->expr, &ul, t);
            break;
        case ASM_OPERAND_SSE:
            if (!expr_type(p->expr, &et)) {
                weak_compile_error(t->line_no, t->col_no, "Cannot take type of expression");
            }
            if (raw[i].size > 8) {
                /* Big value is passed by address. */
                value = cast_to_type(object_address(p->expr, t), &ul, t);
            } else if (type_is_struct_object(&et)) {
                value = value_at(object_address(p->expr, t), &ul, t);
            } else if (data_type_is_float(et.dt) && !type_is_pointer(&et)) {
                /* Bits of value are kept. */
                struct ast_node *at = ast_binary_init(TOK_PLUS, sym(ptr, t), int_lit((int64_t) i * 8, t), t->line_no, t->col_no);
                struct type      ft = { .dt = et.dt };
                slot  = value_at(at, &ft, t);
                value = p->expr;
            } else {
                value = cast_to_type(p->expr, &ul, t);
            }
            break;
        }

        vector_push_back(*out, ast_binary_init(
            TOK_ASSIGN, slot ? slot : chunk_at(ptr, i * 8, 8, t), value, t->line_no, t->col_no
        ));
    }

    ast_array_t args = {0};
    vector_push_back(args, sym(ptr, t));
    if (labels->count == 0) {
        vector_push_back(*out, call_of(name, &args, t));
    } else {
        struct type taken_type = { .dt = D_T_INT };
        char        taken[64];
        snprintf(taken, sizeof (taken), "__asm_r%u", tmp_idx);
        vector_push_back(*out, make_var(taken, &taken_type, call_of(name, &args, t), t));
        ident_put_typed(taken, IDENT_OBJECT, &taken_type);

        vector_foreach(*labels, i) {
            ast_array_t body = {0};
            vector_push_back(body, make_goto(vector_at(*labels, i), t));
            vector_push_back(*out, ast_if_init(
                bin(TOK_EQ, sym(taken, t), int_lit((int64_t) i + 1, t), t),
                make_compound(&body, t), NULL, t->line_no, t->col_no
            ));
        }
    }
    weak_free(label_names);

    /* int __fcc_asm_<unit>_<N>(char *slots); */
    struct token      pn     = *t;
    struct ast_node **params = weak_calloc(1, sizeof (struct ast_node *));
    pn.data = "slots";
    params[0] = make_decl(&cp, &pn, NULL, NULL, t->line_no, t->col_no);
    vector_push_back(hoisted_protos, ast_fn_decl_init(
        labels->count > 0 ? D_T_INT : D_T_VOID, 0, strdup(name),
        ast_compound_init(1, params, t->line_no, t->col_no),
        NULL, t->line_no, t->col_no
    ));

    weak_free(raw);
}

/* GNU asm statement:

     asm [volatile] [inline] [goto] (template
         [: outputs [: inputs [: clobbers [: labels]]]]);

   Empty template is compiler barrier, like
   `asm volatile ("" : : : "memory")`, which does nothing, since
   memory accesses are not reordered. Input operands are evaluated,
   output operands keep their values. Fences and `pause` are known
   (see asm_template_kind()), other templates are assembled by
   assembler of the system (see emit_asm_call()). */
static void parse_asm_stmt(ast_array_t *out)
{
    struct token *t       = peek_next();
    asm_parsed_t  ops     = {0};
    char          clobbers[256] = {0};
    asm_labels_t  labels  = {0};

    while (is(TOK_VOLATILE) || is(TOK_INLINE) || is(TOK_GOTO)) {
        peek_next();
    }

    require_char('(');
    char *text = parse_asm_template();

    if (accept_char(':')) {
        parse_asm_operands(&ops, /*output=*/1);
        if (accept_char(':')) {
            parse_asm_operands(&ops, /*output=*/0);
            /* Clobbers. */
            if (accept_char(':')) {
                while (is(TOK_STRING_LITERAL) || is(TOK_COMMA)) {
                    struct token *c = peek_next();
                    if (c->type != TOK_STRING_LITERAL) {
                        continue;
                    }
                    if (clobbers[0]) {
                        strncat(clobbers, ",", sizeof (clobbers) - strlen(clobbers) - 1);
                    }
                    asm_string_append(clobbers, sizeof (clobbers), c);
                }
            }
            /* Labels of `asm goto`. */
            if (accept_char(':')) {
                do {
                    vector_push_back(labels, require_token(TOK_SYMBOL));
                } while (accept(TOK_COMMA));
            }
        }
    }
    require_char(')');
    require_char(';');

    enum asm_kind kind = asm_template_kind(text);

    if (kind == ASM_UNKNOWN) {
        emit_asm_call(out, t, text, &ops, clobbers, &labels);
        vector_free(ops);
        vector_free(labels);
        weak_free(text);
        return;
    }

    /* Values of inputs are used by asm, not discarded. */
    vector_foreach(ops, i) {
        struct asm_parsed *p = &vector_at(ops, i);
        if (p->op.output) {
            ast_node_cleanup(p->expr);
            continue;
        }
        p->expr->void_cast = 1;
        vector_push_back(*out, p->expr);
    }
    vector_free(ops);
    vector_free(labels);
    weak_free(text);

    if (kind == ASM_FENCE) {
        ast_array_t args = {0};
        vector_push_back(args, int_lit(5 /* __ATOMIC_SEQ_CST */, t));
        vector_push_back(*out, call_of("atomic_thread_fence", &args, t));
    }
}

/* `goto label;`, which cleans objects not alive at the label. */
static struct ast_node *make_goto(struct token *label, struct token *t)
{
    struct ast_node *jump = ast_goto_init(strdup(label->data), t->line_no, t->col_no);

    vector_push_back(fn_gotos, label);
    if (cleanups.count > 0) {
        ast_array_t body = {0};
        vector_push_back(body, jump);
        jump = make_compound(&body, t);
        jump_put(&goto_jumps, label->data, jump, t);
    }
    return jump;
}

static void parse_stmt_inner(ast_array_t *out)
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
        if (loops_depth == 0 && switch_depth == 0) {
            weak_compile_error(t->line_no, t->col_no, "Break statement not within loop or switch");
        }
        require_char(';');
        cleanup_calls(out, vector_back(break_marks), t);
        vector_push_back(*out, ast_break_init(t->line_no, t->col_no));
        /* Switch may be lowered to `goto`, see lower_switch(). */
        if (breakables.count > 0 && vector_back(breakables)) {
            vector_push_back(vector_back(breakables)->breaks, vector_back(*out));
        }
        return;
    case TOK_CONTINUE:
        peek_next();
        if (loops_depth == 0) {
            weak_compile_error(t->line_no, t->col_no, "Continue statement not within a loop");
        }
        require_char(';');
        cleanup_calls(out, vector_back(continue_marks), t);
        vector_push_back(*out, ast_continue_init(t->line_no, t->col_no));
        return;
    case TOK_CASE:
    case TOK_DEFAULT: /* Fall through. */
        if (switch_depth == 0) {
            weak_compile_error(t->line_no, t->col_no, "`%s` label not within a switch statement", tok_to_string(t->type));
        }
        parse_nested_case(out);
        return;
    case TOK_GOTO: {
        peek_next();
        struct token *label = require_token(TOK_SYMBOL);
        require_char(';');
        vector_push_back(*out, make_goto(label, t));
        return;
    }
    case TOK_ASM:
        parse_asm_stmt(out);
        return;
    case TOK_ATTRIBUTE:
        /* __attribute__((fallthrough)); */
        if (!is_decl_start(peek_ahead(1)) || tok_is(peek_ahead(1), '(')) {
            struct token *rollback = tok_begin;
            skip_gnu_attributes();
            if (accept(TOK_SEMICOLON)) {
                return;
            }
            /* Attributes of declaration are its specifiers:
               __attribute__ ((unused)) int x; */
            if (is_decl_start(peek_current())) {
                tok_begin = rollback;
                parse_local_decl(out);
                return;
            }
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

    /* Labeled statement (C11, 6.8.1). */
    if (t->type == TOK_SYMBOL && tok_is(peek_ahead(1), ':')) {
        peek_next();
        peek_next();
        vector_foreach(fn_labels, i) {
            if (!strcmp(vector_at(fn_labels, i)->data, t->data)) {
                weak_compile_error(t->line_no, t->col_no, "Label `%s` is already defined", t->data);
            }
        }
        vector_push_back(fn_labels, t);
        jump_put(&label_jumps, t->data, NULL, t);
        vector_push_back(*out, ast_label_init(strdup(t->data), t->line_no, t->col_no));
        skip_gnu_attributes();
        /* Label at the end of block. */
        if (!is_char('}')) {
            parse_stmt_inner(out);
        }
        return;
    }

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
    struct ast_compound *params   = d->params->ast;
    ast_array_t          prologue = {0};

    cur_fn_name      = d->name->data;
    cur_fn_ret       = (struct type) { .dt = ret->dt, .ptr_depth = ret->ptr_depth };
    cur_fn_variadic  = d->variadic;
    cur_fn_gp_params = 0;
    cur_fn_fp_params = 0;
    for (uint64_t i = 0; i < params->size; ++i) {
        struct ast_var_decl *var = params->stmts[i]->ast;
        if (!data_type_is_float(var->dt) || var->ptr_depth > 0) {
            ++cur_fn_gp_params;
        } else {
            ++cur_fn_fp_params;
        }
    }

    scope_start();
    for (uint64_t i = 0; i < params->size; ++i) {
        struct ast_node *param = params->stmts[i];
        assert(param->type == AST_VAR_DECL);
        struct ast_var_decl *var = param->ast;

        if (var->name[0] == '\0' || !strcmp(var->name, "__arg_")) {
            weak_compile_error(param->line_no, param->col_no, "Parameter name omitted");
        }

        struct type t = { .dt = var->dt, .ptr_depth = var->ptr_depth, .type_name = var->type_name };
        ident_put_typed(var->name, IDENT_OBJECT, &t);

        /* Copy of structure, which is passed by value. */
        if (!strncmp(var->name, "__arg_", 6)) {
            struct token loc  = *d->name;
            struct type  st   = t;
            const char  *name = var->name + 6;

            st.ptr_depth = 0;
            loc.data = (char *) name;
            ident_put_typed(name, IDENT_OBJECT, &st);
            vector_push_back(prologue, make_decl(&st, &loc, NULL, NULL, param->line_no, param->col_no));
            vector_push_back(prologue, make_copy(
                char_ptr(sym(name, d->name), d->name),
                char_ptr(sym(var->name, d->name), d->name),
                type_size(&st, d->name),
                d->name
            ));
        }
    }

    struct type saved = cur_sret;
    if (d->is_fn && ret->dt == D_T_STRUCT && ret->ptr_depth == 1 && params->size > 0 &&
        !strcmp(((struct ast_var_decl *) params->stmts[0]->ast)->name, "__return")) {
        cur_sret = *ret;
        cur_sret.ptr_depth = 0;
    }

    vector_clear(fn_labels);
    vector_clear(fn_gotos);

    vector_clear(cleanups);
    vector_clear(break_marks);
    vector_clear(continue_marks);
    jumps_free(&goto_jumps);
    jumps_free(&label_jumps);

    struct ast_node *body = parse_compound();
    scope_end();
    cur_sret = saved;
    cleanup_gotos();

    vector_foreach(fn_gotos, i) {
        struct token *g     = vector_at(fn_gotos, i);
        bool          found = 0;
        vector_foreach(fn_labels, j)
            found |= !strcmp(vector_at(fn_labels, j)->data, g->data);
        if (!found) {
            weak_compile_error(g->line_no, g->col_no, "Label `%s` is not defined", g->data);
        }
    }

    /* Prologue goes before the body. */
    if (prologue.count > 0) {
        struct ast_compound *b = body->ast;
        b->stmts = weak_realloc(b->stmts, (b->size + prologue.count) * sizeof (struct ast_node *));
        memmove(b->stmts + prologue.count, b->stmts, b->size * sizeof (struct ast_node *));
        memcpy(b->stmts, prologue.data, prologue.count * sizeof (struct ast_node *));
        b->size += prologue.count;
        vector_free(prologue);
    }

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

/* Earlier file scope declaration of object `name` without
   initializer becomes `extern` one. */
static void tentative_to_declaration(ast_array_t *out, const char *name)
{
    vector_foreach_back(*out, i) {
        struct ast_node *n = vector_at(*out, i);

        if (n->type == AST_VAR_DECL) {
            struct ast_var_decl *v = n->ast;
            if (!strcmp(v->name, name) && !v->body && v->storage != AST_STORAGE_EXTERN) {
                v->storage = AST_STORAGE_EXTERN;
            }
        } else if (n->type == AST_ARRAY_DECL) {
            struct ast_array_decl *a = n->ast;
            if (!strcmp(a->name, name) && !a->body && a->storage != AST_STORAGE_EXTERN) {
                a->storage = AST_STORAGE_EXTERN;
            }
        }
    }
}

/* Function declared with typedef name of function type:

     typedef int fn(int);
     fn f;

   `d` gets parameters and `t` gets returned type, as if
   it was `int f(int);`. */
static void typedef_fn_declarator(struct decl_spec *spec, struct declarator *d, struct type *t)
{
    struct ident *id     = spec->typedef_name ? ident_lookup(spec->typedef_name) : NULL;
    struct type   ret    = {0};
    ast_array_t   params = {0};

    if (id && id->kind == IDENT_TYPEDEF) {
        d->variadic    = id->is_variadic;
        d->param_count = id->params_count;
        d->param_types = weak_calloc(id->params_count + 1, sizeof (struct type));
        for (uint32_t i = 0; i < id->params_count; ++i) {
            struct token unnamed = { .data = "" };
            struct type  p       = id->params[i];
            type_copy(&d->param_types[i], &p);
            /* Structure is passed by address, see parse_params(). */
            if (p.dt == D_T_STRUCT && p.ptr_depth == 0) {
                unnamed.data = "__arg_";
                p.ptr_depth  = 1;
            }
            vector_push_back(params, make_decl(&p, &unnamed, NULL, NULL, spec->line_no, spec->col_no));
        }
    }

    fn_type_ret(t, &ret);
    type_free(t);
    *t        = ret;
    d->is_fn  = 1;
    d->params = ast_compound_init(params.count, params.data, spec->line_no, spec->col_no);
}

/* Prototype or definition of function of type `t`, which is freed.
   \return Whether there is a body. */
static bool declare_fn(ast_array_t *out, struct decl_spec *spec, struct declarator *d, struct type *t, bool first)
{
    if (t->dims_count > 0) {
        weak_compile_error(d->name->line_no, d->name->col_no, "Function cannot return array");
    }

    if (spec->is_thread_local) {
        weak_compile_error(d->name->line_no, d->name->col_no, "Function declared _Thread_local");
    }

    /* Internal linkage is kept by later declarations, so is
       the name of symbol. */
    struct ident *prev      = ident_lookup(d->name->data);
    bool          is_static = spec->is_static || (prev && prev->kind == IDENT_FUNCTION && prev->is_static);
    char          asm_name[128] = {0};

    if (d->asm_name[0]) {
        snprintf(asm_name, sizeof (asm_name), "%s", d->asm_name);
    } else if (prev && prev->kind == IDENT_FUNCTION && prev->asm_name) {
        snprintf(asm_name, sizeof (asm_name), "%s", prev->asm_name);
    }

    struct sym_attr attr = spec->sym;
    sym_attr_merge(&attr, &d->sym);
    if (!sym_attr_empty(&attr)) {
        sym_attr_put(asm_name[0] ? asm_name : d->name->data, &attr);
    }

    /* Attribute of prototype is kept by definition. */
    bool fn_unused = ((spec->attrs | d->attrs) & ATTR_UNUSED) || (prev && prev->kind == IDENT_FUNCTION && prev->is_unused);

    ident_put_typed(d->name->data, IDENT_FUNCTION, t);
    struct ident *fn_id = ident_lookup(d->name->data);
    fn_id->is_static = is_static;
    fn_id->is_unused = fn_unused;
    if (asm_name[0]) {
        fn_id->asm_name = strdup(asm_name);
    }
    fn_id->params = d->param_types;
    fn_id->params_count = d->param_count;
    d->param_types = NULL;

    /* Structure is returned through hidden pointer, which is
       the first argument (as for SysV ABI MEMORY class). */
    if (type_is_struct_object(t)) {
        struct ast_compound *ps   = d->params->ast;
        struct type          rt   = *t;
        struct token         loc  = *d->name;

        rt.ptr_depth = 1;
        loc.data = "__return";
        fn_id->sret = 1;
        ps->stmts = weak_realloc(ps->stmts, (ps->size + 1) * sizeof (struct ast_node *));
        memmove(ps->stmts + 1, ps->stmts, ps->size * sizeof (struct ast_node *));
        ps->stmts[0] = make_decl(&rt, &loc, NULL, NULL, d->name->line_no, d->name->col_no);
        ++ps->size;
        t->ptr_depth = 1;
    }

    /* GNU `extern inline` definition is used only for inlining,
       external definition is in other translation unit, like
       glibc `error()` wrapper, which uses __builtin_va_arg_pack().
       Body is dropped, declaration is just a prototype. */
    bool body_dropped = 0;
    if (first && is_char('{') && spec->is_extern && spec->is_inline &&
        ((spec->attrs | d->attrs) & ATTR_GNU_INLINE)) {
        skip_braced();
        body_dropped = 1;
    }

    if (first && is_char('{')) {
        struct ast_node *fn = parse_fn_def(spec, d, t);
        if (is_static) {
            ((struct ast_fn_decl *) fn->ast)->storage = AST_STORAGE_STATIC;
        }
        ((struct ast_fn_decl *) fn->ast)->variadic = d->variadic;
        ((struct ast_fn_decl *) fn->ast)->is_inline = spec->is_inline;
        fn->attr_unused = fn_unused;
        vector_push_back(*out, fn);
        type_free(t);
        return 1;
    }

    /* Prototype. */
    vector_push_back(*out, ast_fn_decl_init(
        t->dt,
        t->ptr_depth,
        strdup(asm_name[0] ? asm_name : d->name->data),
        d->params,
        /*body=*/NULL,
        spec->line_no,
        spec->col_no
    ));
    struct ast_fn_decl *decl = vector_back(*out)->ast;

    if (is_static) {
        decl->storage = AST_STORAGE_STATIC;
    }
    decl->variadic = d->variadic;
    decl->is_asm_alias = asm_name[0] && strcmp(asm_name, d->name->data) != 0;
    vector_back(*out)->attr_unused = fn_unused;

    type_free(t);
    return body_dropped;
}

/* External declaration (C11, 6.9). */
/* __asm__ ("..."); at file scope. */
static void parse_file_asm()
{
    require_token(TOK_ASM);
    while (is_type_qualifier(peek_current()->type)) {
        peek_next();
    }
    require_char('(');

    struct token *t = peek_current();
    if (t->type != TOK_STRING_LITERAL) {
        weak_compile_error(t->line_no, t->col_no, "String literal expected");
    }

    struct ast_node *text = parse_string_literal();
    asm_file_add(((struct ast_string *) text->ast)->value);
    ast_node_cleanup(text);
    require_char(')');
    require_char(';');
}

static void parse_external_decl(ast_array_t *out)
{
    if (accept(TOK_SEMICOLON)) {
        return;
    }

    if (is(TOK_STATIC_ASSERT)) {
        parse_static_assert();
        return;
    }

    if (is(TOK_ASM)) {
        parse_file_asm();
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
        cur_unused = ((spec.attrs | d.attrs) & ATTR_UNUSED) != 0;
        type_of(&t, &spec, &d);

        if (spec.is_typedef && d.is_fn) {
            /* `typedef int fn(int);` */
            struct type fn = {0};
            fn_type_make(&fn, &t, fn_signature(d.param_types, d.param_count));
            ident_put_typed(d.name->data, IDENT_TYPEDEF, &fn);
            type_free(&fn);
            type_free(&t);
            declarator_free_params(&d);
            continue;
        }

        if (spec.is_typedef) {

            /* typedef struct { ... } name; */
            if (first && out->count > 0 && t.dt == D_T_STRUCT && t.type_name &&
                !strncmp(t.type_name, "__anon_struct_", 14) && vector_back(*out)->type == AST_STRUCT_DECL) {
                struct ast_struct_decl *decl = vector_back(*out)->ast;
                if (!strcmp(decl->name, t.type_name)) {
                    struct tag *tag = tag_lookup(t.type_name);
                    if (tag) {
                        weak_free(tag->name);
                        tag->name = strdup(d.name->data);
                    }
                    weak_free(decl->name);
                    decl->name = strdup(d.name->data);
                    weak_free(t.type_name);
                    t.type_name = strdup(d.name->data);
                    weak_free(spec.type.type_name);
                    spec.type.type_name = strdup(d.name->data);
                }
            }

            transparent_union(&t, spec.attrs | d.attrs, d.name);
            typedef_align(&t, &spec, &d);
            ident_put_typed(d.name->data, IDENT_TYPEDEF, &t);
            type_free(&t);
            first = 0;
            continue;
        }

        /* `typedef int fn(int); fn f;` declares function. */
        if (!d.is_fn && type_is_fn(&t) && t.ptr_depth == 0 && t.dims_count == 0) {
            typedef_fn_declarator(&spec, &d, &t);
        }

        if (!d.is_fn) {
            ident_put_typed(d.name->data, IDENT_OBJECT, &t);
            /* Tentative definition (C11, 6.9.2): earlier declaration
               without initializer is not a definition, if the
               object is declared again. */
            if (!spec.is_extern) {
                tentative_to_declaration(out, d.name->data);
            }
            vector_push_back(*out, parse_static_object(
                &spec, &d, &t,
                spec.is_static ? AST_STORAGE_STATIC
                    : spec.is_extern ? AST_STORAGE_EXTERN
                    : AST_STORAGE_GLOBAL,
                /*file_scope=*/1
            ));
            set_thread_local(vector_back(*out), spec.is_thread_local);
            struct ident *id = ident_lookup(d.name->data);
            type_free(&id->type);
            type_copy(&id->type, &t);
            type_free(&t);
            first = 0;
            continue;
        }

        /* Definition has no `;` after it. */
        if (declare_fn(out, &spec, &d, &t, first)) {
            cur_unused = 0;
            decl_spec_free(&spec);
            return;
        }
        first = 0;
    } while (accept(TOK_COMMA));

    cur_unused = 0;
    require_char(';');
    decl_spec_free(&spec);
}

void parse_set_short_wchar(bool on)
{
    short_wchar = on;
}

static void reset_state(const struct token *begin, const struct token *end)
{
    tok_begin       = (struct token *) begin;
    tok_end         = (struct token *) end;
    loops_depth     = 0;
    switch_depth    = 0;
    vector_clear(switches);
    vector_clear(breakables);
    vector_clear(hoisted_protos);
    asm_thunks_reset();
    sym_attr_reset();
    attr_sym        = NULL;
    scope_depth     = 0;
    anon_struct_idx = 0;
    init_idx        = 0;
    file_idx        = 0;
    lexed_file      = weak_source_filename();
    cur_unused      = 0;
    need_abort      = 0;
    tmp_idx         = 0;

    memset(&tok_eof, 0, sizeof (tok_eof));
    tok_eof.type = TOK_EOF;
    if (end > begin) {
        tok_eof.line_no = (end - 1)->line_no;
        tok_eof.col_no  = (end - 1)->col_no;
    }

    vector_init(idents);
    memset(ident_buckets, 0, sizeof (ident_buckets));
}

struct ast_node *parse(const struct token *begin, const struct token *end)
{
    ast_array_t global_stmts = {0};

    reset_state(begin, end);

    while (!is(TOK_EOF)) {
        uint64_t before = global_stmts.count;

        parse_external_decl(&global_stmts);

        /* These go before the function. */
        for (uint64_t i = 0; i < hoisted_protos.count; ++i) {
            vector_push_back(global_stmts, NULL);
        }
        memmove(global_stmts.data + before + hoisted_protos.count, global_stmts.data + before,
                (global_stmts.count - before - hoisted_protos.count) * sizeof (struct ast_node *));
        for (uint64_t i = 0; i < hoisted_protos.count; ++i) {
            vector_at(global_stmts, before + i) = vector_at(hoisted_protos, i);
        }
        vector_clear(hoisted_protos);
    }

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
        struct ident *id = &vector_at(idents, i);
        weak_free(id->name);
        type_free(&id->type);
        for (uint32_t p = 0; p < id->params_count; ++p) {
            type_free(&id->params[p]);
        }
        weak_free(id->params);
    }
    vector_free(idents);
    tags_free();
    vector_foreach(borrowed_names, i) {
        weak_free(vector_at(borrowed_names, i));
    }
    vector_free(borrowed_names);
    vector_foreach(overridden_values, i) {
        ast_node_cleanup(vector_at(overridden_values, i));
    }
    vector_free(overridden_values);
    vector_free(array_values);
    vector_free(bitfield_values);
    vector_free(fn_labels);
    vector_free(fn_gotos);
    vector_free(switches);
    vector_free(breakables);
    vector_free(hoisted_protos);
    vector_free(cleanups);
    vector_free(break_marks);
    vector_free(continue_marks);
    vector_free(goto_jumps);
    vector_free(label_jumps);
    if (pending.count > 0) {
        weak_compile_error(0, 0, "Compound literals with static storage are not supported");
    }
    vector_free(pending);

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
