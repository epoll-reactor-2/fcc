/* back_end.c - ISA-agnostic basic utilities.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#include "back_end/back_end.h"
#include "back_end/elf.h"
#include "util/compiler.h"
#include "back_end/emit.h"
#include "middle_end/ir/ir.h"
#include "util/crc32.h"
#include "util/diagnostic.h"
#include "util/sym_attr.h"
#include "util/unreachable.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static struct codegen_output *output_code;
static instr_vector_t        *text_section;
static uint64_t               text_seek;

uint64_t back_end_seek()
{
    return text_seek;
}

void back_end_seek_set(uint64_t seek)
{
    text_seek = seek;
}

void back_end_put(const uint8_t *code, uint64_t size)
{
    /* Writes `size` bytes at the current seek. Already emitted
       bytes are overwritten in place (needed to patch jumps and
       to lay out the `_start` stub once `main` offset is known),
       the vector only grows when we write past its end. */
    for (uint64_t i = 0; i < size; ++i) {
        uint64_t at = text_seek + i;

        while (text_section->count <= at)
            vector_push_back(*text_section, (uint8_t) 0);

        vector_at(*text_section, at) = code[i];
    }

    text_seek += size;
}

static uint64_t calculate_strtab_size(symtab_vector_t *v)
{
    uint64_t len = 0;

    vector_foreach(*v, i) {
        struct elf_symtab_entry *e = &vector_at(*v, i);

        len += strlen(e->name) + 1;
    }

    return len;
}

void back_end_emit_sym(const char *name, uint64_t off)
{
    struct elf_symtab_entry entry = {0};
    strncpy(entry.name, name, sizeof (entry.name) - 1);
    entry.off = off;

    vector_push_back(output_code->symtab, entry);
}

void back_end_init(struct codegen_output *output)
{
    output_code = output;
    text_seek   = 0;

    hashmap_init(&output_code->fn_offsets, 32);

    text_section = &output->instrs;
}

void back_end_emit(struct codegen_output *output, const char *path)
{
    uint64_t text_size   = output->instrs.count;
    uint64_t strtab_size = calculate_strtab_size(&output->symtab);

    struct {
        const char *name;
        uint64_t    size;
    } sections[] = {
        { ".text",     text_size   },
        { ".strtab",   strtab_size },
        { ".shstrtab", 40          }, /* Enough to place 4 sections (with symtab). */
    };

    for (uint64_t i = 0; i < __weak_array_size(sections); ++i)
        elf_init_section(output, sections[i].name, sections[i].size);

    elf_init_symtab(output, output->symtab.count);

    struct elf_entry elf = {
        .filename = path,
        .output   = *output
    };

    elf_init(&elf);
    elf_exit(&elf);

    output_code = NULL;
    text_section = NULL;
    text_seek = 0;
}



/**********************************************
 **        Relocatable object file           **
 **********************************************/
#define OBJ_SHT_PROGBITS           1
#define OBJ_SHT_SYMTAB             2
#define OBJ_SHT_STRTAB             3
#define OBJ_SHT_RELA               4
#define OBJ_SHT_NOTE               7
#define OBJ_SHT_NOBITS             8
#define OBJ_SHT_INIT_ARRAY         14
#define OBJ_SHT_FINI_ARRAY         15
#define OBJ_SHF_WRITE              (1 << 0)
#define OBJ_SHF_ALLOC              (1 << 1)
#define OBJ_SHF_EXECINSTR          (1 << 2)
#define OBJ_SHF_INFO_LINK          (1 << 6)
#define OBJ_SHF_TLS                (1 << 10)
#define OBJ_STB_LOCAL              0
#define OBJ_STB_GLOBAL             1
#define OBJ_STB_WEAK               2
#define OBJ_STT_NOTYPE             0
#define OBJ_STT_OBJECT             1
#define OBJ_STT_FUNC               2
#define OBJ_STT_TLS                6
#define OBJ_STV_HIDDEN             2
#define OBJ_R_X86_64_64            1
#define OBJ_R_X86_64_PC32          2
#define OBJ_R_X86_64_PLT32         4
#define OBJ_R_X86_64_GOTTPOFF      22
#define OBJ_R_X86_64_REX_GOTPCRELX 42

static bool obj_function_sections;
static bool obj_data_sections;

void back_end_set_separate_sections(bool functions, bool data)
{
    obj_function_sections = functions;
    obj_data_sections = data;
}

#if defined CONFIG_USE_BACKEND_X86_64
struct packed elf_rela {
    uint64_t off;
    uint64_t info;
    int64_t  addend;
};

typedef vector_t(char)            byte_vector_t;
typedef vector_t(struct elf_rela) rela_vector_t;

struct obj_reloc {
    uint64_t off;
    uint32_t type;
    /* Index in `syms` of object. */
    uint64_t sym;
    int64_t  addend;
};

struct obj_section {
    char                       name[256];
    uint32_t                   type;
    uint64_t                   flags;
    uint64_t                   align;
    uint64_t                   size;
    /* Empty for sections without bytes in file (.bss). */
    byte_vector_t              bytes;
    vector_t(struct obj_reloc) relocs;
};

struct obj_sym {
    const char *name;
    uint8_t     bind;
    uint8_t     type;
    uint8_t     visibility;
    /* Index in `sections` of object + 1, or 0 if symbol is
       not defined. */
    uint64_t    section;
    uint64_t    value;
    uint64_t    size;
};

/* Contents of relocatable object file. */
struct obj {
    vector_t(struct obj_section) sections;
    vector_t(struct obj_sym)     syms;
    /* Hash of name -> index in `syms` + 1. */
    hashmap_t                    sym_map;
};

/* Function in the code, which is generated as a whole. */
struct obj_fn {
    uint64_t off;
    uint64_t end;
    uint64_t section;
    /* Offset in its section. */
    uint64_t value;
};

static int obj_sym_cmp(const void *l, const void *r)
{
    const struct elf_symtab_entry *a = l;
    const struct elf_symtab_entry *b = r;
    return a->off < b->off ? -1 : a->off > b->off;
}

static uint64_t obj_align_up(uint64_t v, uint64_t align)
{
    return (v + align - 1) / align * align;
}

static bool obj_name_is(const char *name, const char *section)
{
    size_t len = strlen(section);
    return !strncmp(name, section, len) && (name[len] == '\0' || name[len] == '.');
}

/* Section, which is created when it is needed first. Type of
   section depends on its name, as in GNU as. */
static uint64_t obj_section(struct obj *o, const char *name, uint64_t flags)
{
    vector_foreach(o->sections, i) {
        struct obj_section *s = &vector_at(o->sections, i);
        if (!strcmp(s->name, name)) {
            s->flags |= flags;
            return i;
        }
    }

    struct obj_section s = {
        .type  = OBJ_SHT_PROGBITS,
        .flags = flags,
        .align = 1
    };
    if (strlen(name) >= sizeof (s.name))
        weak_fatal_error("Too long name of section `%s`", name);
    strcpy(s.name, name);

    if (obj_name_is(name, ".bss") || obj_name_is(name, ".tbss"))
        s.type = OBJ_SHT_NOBITS;
    if (obj_name_is(name, ".init_array"))
        s.type = OBJ_SHT_INIT_ARRAY;
    if (obj_name_is(name, ".fini_array"))
        s.type = OBJ_SHT_FINI_ARRAY;
    if (obj_name_is(name, ".note") && strcmp(name, ".note.GNU-stack"))
        s.type = OBJ_SHT_NOTE;

    vector_push_back(o->sections, s);
    return o->sections.count - 1;
}

/* Place for `size` bytes (zeroes if `data` is NULL).
   Returns their offset. */
static uint64_t obj_put(struct obj *o, uint64_t section, const uint8_t *data, uint64_t size, uint64_t align)
{
    struct obj_section *s   = &vector_at(o->sections, section);
    uint64_t            off = obj_align_up(s->size, align);

    s->align = align > s->align ? align : s->align;
    s->size  = off + size;

    if (s->type == OBJ_SHT_NOBITS) {
        if (data)
            weak_fatal_error("Initialized data in section `%s`", s->name);
        return off;
    }

    while (s->bytes.count < off)
        vector_push_back(s->bytes, 0);
    for (uint64_t i = 0; i < size; ++i)
        vector_push_back(s->bytes, data ? (char) data[i] : 0);
    return off;
}

/* Names are compared too, since hashes may be the same. */
static int64_t obj_sym_find(struct obj *o, const char *name)
{
    bool     ok = 0;
    uint64_t i  = hashmap_get(&o->sym_map, crc32_string(name), &ok);

    if (!ok)
        return -1;
    if (!strcmp(vector_at(o->syms, i).name, name))
        return (int64_t) i;
    vector_foreach(o->syms, j)
        if (!strcmp(vector_at(o->syms, j).name, name))
            return (int64_t) j;
    return -1;
}

static void obj_sym_add(struct obj *o, struct obj_sym s)
{
    const struct sym_attr *attr = sym_attr_get(s.name);

    if (attr && attr->weak && s.bind == OBJ_STB_GLOBAL)
        s.bind = OBJ_STB_WEAK;
    if (attr && attr->hidden)
        s.visibility = OBJ_STV_HIDDEN;

    if (!hashmap_has(&o->sym_map, crc32_string(s.name)))
        hashmap_put(&o->sym_map, crc32_string(s.name), o->syms.count);
    vector_push_back(o->syms, s);
}

/* Index of symbol, which is added as undefined, if it is not
   defined in the unit. */
static uint64_t obj_sym_ref(struct obj *o, const char *name)
{
    int64_t idx = obj_sym_find(o, name);
    if (idx >= 0)
        return (uint64_t) idx;

    struct obj_sym s = { .name = name, .bind = OBJ_STB_GLOBAL, .type = OBJ_STT_NOTYPE };
    obj_sym_add(o, s);
    return o->syms.count - 1;
}

static void obj_reloc_add(struct obj *o, uint64_t section, uint64_t off, uint32_t type, uint64_t sym, int64_t addend)
{
    struct obj_reloc r = { .off = off, .type = type, .sym = sym, .addend = addend };
    vector_push_back(vector_at(o->sections, section).relocs, r);
}

static bool obj_fn_is_static(const struct ir_unit *unit, const char *name)
{
    for (struct ir_node *it = unit ? unit->fn_decls : NULL; it; it = it->next) {
        struct ir_fn_decl *decl = it->ir;
        if (!strcmp(decl->name, name))
            return decl->is_static;
    }
    return 0;
}

/* Relocation in the generated code belongs to section of
   function, which offset is in. */
static struct obj_fn *obj_fn_at(struct obj_fn *fns, uint64_t count, uint64_t off)
{
    uint64_t lo = 0;
    uint64_t hi = count;

    while (lo < hi) {
        uint64_t mid = (lo + hi) / 2;
        if (off < fns[mid].off)
            hi = mid;
        else if (off >= fns[mid].end)
            lo = mid + 1;
        else
            return &fns[mid];
    }
    weak_unreachable("Relocation out of functions");
}

static uint64_t obj_section_of_fn(struct obj *o, const char *name)
{
    const struct sym_attr *attr = sym_attr_get(name);
    char                   buf[256];

    snprintf(buf, sizeof (buf), "%s%s", obj_function_sections ? ".text." : ".text",
             obj_function_sections ? name : "");
    return obj_section(o, attr && attr->section[0] ? attr->section : buf, OBJ_SHF_ALLOC | OBJ_SHF_EXECINSTR);
}

/* Initialized objects are in .data or .rodata, zeroed ones
   are in .bss. */
static uint64_t obj_section_of_global(struct obj *o, struct ir_global *g)
{
    const struct sym_attr *attr   = sym_attr_get(g->name);
    /* Address is written there by dynamic linker. */
    bool                   ro     = g->data && g->is_const && g->relocs_count == 0;
    const char            *prefix = g->is_tls ? (g->data ? ".tdata" : ".tbss")
                                  : !g->data  ? ".bss"
                                  : ro        ? ".rodata"
                                  : ".data";
    uint64_t               flags  = OBJ_SHF_ALLOC | (ro ? 0 : OBJ_SHF_WRITE) | (g->is_tls ? OBJ_SHF_TLS : 0);
    char                   buf[256];

    if (attr && attr->section[0])
        return obj_section(o, attr->section, flags);

    /* String literals are not separated. */
    if (!obj_data_sections || g->name[0] == '.')
        return obj_section(o, prefix, flags);

    snprintf(buf, sizeof (buf), "%s.%s", prefix, g->name);
    return obj_section(o, buf, flags);
}

static void obj_collect(struct obj *o, struct codegen_output *output)
{
    const struct ir_unit           *unit         = back_end_last_unit();
    uint64_t                        relocs_count = 0;
    const struct back_end_reloc    *relocs       = back_end_relocs(&relocs_count);
    uint64_t                        refs_count   = 0;
    const struct back_end_data_ref *refs         = back_end_data_refs(&refs_count);
    uint64_t                        fns_count    = output->symtab.count;
    struct obj_fn                  *fns          = calloc(fns_count + 1, sizeof (*fns));
    uint64_t                        globals      = unit ? unit->globals_count : 0;
    uint64_t                       *global_sec   = calloc(globals + 1, sizeof (uint64_t));
    uint64_t                       *global_off   = calloc(globals + 1, sizeof (uint64_t));

    memset(o, 0, sizeof (*o));
    hashmap_init(&o->sym_map, 256);

    struct obj_sym null_sym = { .name = "" };
    vector_push_back(o->syms, null_sym);

    /* These always exist. */
    (void) obj_section(o, ".text", OBJ_SHF_ALLOC | OBJ_SHF_EXECINSTR);
    (void) obj_section(o, ".data", OBJ_SHF_ALLOC | OBJ_SHF_WRITE);
    (void) obj_section(o, ".bss",  OBJ_SHF_ALLOC | OBJ_SHF_WRITE);

    /* Functions, sorted by offset to know their sizes. */
    qsort(output->symtab.data, fns_count, sizeof (struct elf_symtab_entry), obj_sym_cmp);

    for (uint64_t i = 0; i < fns_count; ++i) {
        struct elf_symtab_entry *e    = &vector_at(output->symtab, i);
        const struct sym_attr   *attr = sym_attr_get(e->name);
        struct obj_fn           *f    = &fns[i];

        f->off     = e->off;
        f->end     = i + 1 < fns_count ? vector_at(output->symtab, i + 1).off : output->instrs.count;
        f->section = obj_section_of_fn(o, e->name);
        f->value   = obj_put(o, f->section, output->instrs.data + f->off, f->end - f->off,
                             attr && attr->align > 16 ? attr->align : 16);

        struct obj_sym s = {
            .name    = e->name,
            .bind    = obj_fn_is_static(unit, e->name) ? OBJ_STB_LOCAL : OBJ_STB_GLOBAL,
            .type    = OBJ_STT_FUNC,
            .section = f->section + 1,
            .value   = f->value,
            .size    = f->end - f->off
        };
        obj_sym_add(o, s);
    }

    for (uint64_t i = 0; i < globals; ++i) {
        struct ir_global *g = &unit->globals[i];

        if (g->is_extern)
            continue;
        if (g->is_tls && g->relocs_count > 0)
            weak_fatal_error("Thread-local `%s` initialized with address is not supported", g->name);

        global_sec[i] = obj_section_of_global(o, g);
        global_off[i] = obj_put(o, global_sec[i], g->data, g->size, g->align > 0 ? g->align : 1);

        /* Value of thread-local symbol is offset in TLS template. */
        struct obj_sym s = {
            .name    = g->name,
            .bind    = g->is_static ? OBJ_STB_LOCAL : OBJ_STB_GLOBAL,
            .type    = g->is_tls ? OBJ_STT_TLS : OBJ_STT_OBJECT,
            .section = global_sec[i] + 1,
            .value   = global_off[i],
            .size    = g->size
        };
        obj_sym_add(o, s);
    }

    /* Other names of symbols. */
    const char            *name = NULL;
    const struct sym_attr *attr = NULL;
    for (uint64_t i = 0; (attr = sym_attr_at(i, &name)); ++i) {
        if (!attr->alias[0])
            continue;
        int64_t to = obj_sym_find(o, attr->alias);
        if (to < 0 || obj_sym_find(o, name) >= 0)
            weak_fatal_error("`%s` cannot be alias of `%s`", name, attr->alias);
        struct obj_sym s = vector_at(o->syms, to);
        s.name = name;
        s.bind = OBJ_STB_GLOBAL;
        s.visibility = 0;
        obj_sym_add(o, s);
    }

    /* Relocations. Declared objects, which are not used, are not
       symbols: headers declare much more than a unit needs, like
       `signgam` of <math.h>, which is not in libc. Used ones become
       undefined symbols with their relocations. */
    for (uint64_t i = 0; i < relocs_count; ++i) {
        struct obj_fn *f = obj_fn_at(fns, fns_count, relocs[i].off);
        obj_reloc_add(o, f->section, relocs[i].off - f->off + f->value,
                      OBJ_R_X86_64_PLT32, obj_sym_ref(o, relocs[i].sym), relocs[i].addend);
    }

    for (uint64_t i = 0; i < refs_count; ++i) {
        struct obj_fn *f    = obj_fn_at(fns, fns_count, refs[i].off);
        uint64_t       sym  = obj_sym_ref(o, refs[i].sym);
        uint32_t       type = refs[i].tls ? OBJ_R_X86_64_GOTTPOFF
                            : refs[i].got ? OBJ_R_X86_64_REX_GOTPCRELX
                            : OBJ_R_X86_64_PC32;

        /* Undefined thread-local symbol is TLS too. */
        if (refs[i].tls)
            vector_at(o->syms, sym).type = OBJ_STT_TLS;

        obj_reloc_add(o, f->section, refs[i].off - f->off + f->value, type, sym, -4);
    }

    for (uint64_t i = 0; i < globals; ++i) {
        struct ir_global *g = &unit->globals[i];
        for (uint64_t j = 0; j < g->relocs_count; ++j)
            obj_reloc_add(o, global_sec[i], global_off[i] + g->relocs[j].off,
                          OBJ_R_X86_64_64, obj_sym_ref(o, g->relocs[j].sym), g->relocs[j].addend);
    }

    /* Stack is not executable. */
    (void) obj_section(o, ".note.GNU-stack", 0);

    free(fns);
    free(global_sec);
    free(global_off);
}

static void obj_free(struct obj *o)
{
    vector_foreach(o->sections, i) {
        vector_free(vector_at(o->sections, i).bytes);
        vector_free(vector_at(o->sections, i).relocs);
    }
    vector_free(o->sections);
    vector_free(o->syms);
    hashmap_destroy(&o->sym_map);
}

static uint32_t obj_strtab_put(byte_vector_t *tab, const char *s)
{
    uint32_t off = tab->count;
    for (; *s; ++s)
        vector_push_back(*tab, *s);
    vector_push_back(*tab, '\0');
    return off;
}

static void obj_write(FILE *f, const void *data, uint64_t size, const char *path)
{
    if (size > 0 && fwrite(data, 1, size, f) != size)
        weak_fatal_errno("Cannot write `%s`", path);
}

/* ELF file being written. */
struct obj_file {
    FILE                      *f;
    const char                *path;
    uint64_t                   pos;
    vector_t(struct elf_shdr)  shdrs;
    byte_vector_t              shstrtab;
};

/* Append section, returns its index. */
static uint64_t obj_file_section(struct obj_file *out, const char *name, struct elf_shdr h, const void *data)
{
    static const uint8_t zero[64] = {0};
    uint64_t             pad      = obj_align_up(out->pos, h.addralign) - out->pos;

    for (out->pos += pad; pad > 0; ) {
        uint64_t n = pad < sizeof (zero) ? pad : sizeof (zero);
        obj_write(out->f, zero, n, out->path);
        pad -= n;
    }

    h.name_ptr = obj_strtab_put(&out->shstrtab, name);
    h.off      = out->pos;
    if (h.type != OBJ_SHT_NOBITS) {
        obj_write(out->f, data, h.size, out->path);
        out->pos += h.size;
    }
    vector_push_back(out->shdrs, h);
    return out->shdrs.count - 1;
}

void back_end_emit_object(struct codegen_output *output, const char *path)
{
    struct obj                o       = {0};
    struct obj_file           out     = { .path = path };
    vector_t(struct elf_sym)  symtab  = {0};
    byte_vector_t             strtab  = {0};
    char                      name[300];

    obj_collect(&o, output);

    /* Local symbols go first in symbol table (stable order). */
    uint64_t *sym_idx      = calloc(o.syms.count + 1, sizeof (uint64_t));
    uint64_t  first_global = 0;

    vector_push_back(strtab, '\0');
    for (int pass = 0; pass < 2; ++pass) {
        vector_foreach(o.syms, i) {
            struct obj_sym *s = &vector_at(o.syms, i);
            if ((s->bind == OBJ_STB_LOCAL) != (pass == 0))
                continue;
            struct elf_sym e = {
                .name  = i == 0 ? 0 : obj_strtab_put(&strtab, s->name),
                .info  = (uint8_t) ((s->bind << 4) | s->type),
                .other = s->visibility,
                /* Sections of object follow the empty one. */
                .shndx = (uint16_t) s->section,
                .value = s->value,
                .size  = s->size
            };
            sym_idx[i] = symtab.count;
            vector_push_back(symtab, e);
        }
        if (pass == 0)
            first_global = symtab.count;
    }

    /* SHN_LORESERVE. */
    if (o.sections.count * 2 + 4 >= 0xFF00)
        weak_fatal_error("Too many sections in `%s`", path);

    out.f = fopen(path, "wb");
    if (!out.f)
        weak_fatal_errno("Cannot open `%s`", path);

    struct elf_fhdr fhdr = {
        .ident     = { 0x7F, 'E', 'L', 'F', /*64-bit=*/2, /*LE=*/1, /*version=*/1, /*SysV=*/0 },
        .type      = /*ET_REL=*/1,
        .machine   = /*x86-64=*/0x3E,
        .version   = 1,
        .ehsize    = sizeof (struct elf_fhdr),
        .shentsize = sizeof (struct elf_shdr)
    };

    /* Header is written last, when offsets are known. */
    obj_write(out.f, &fhdr, sizeof (fhdr), path);
    out.pos = sizeof (fhdr);

    struct elf_shdr null_shdr = {0};
    vector_push_back(out.shdrs, null_shdr);
    vector_push_back(out.shstrtab, '\0');

    vector_foreach(o.sections, i) {
        struct obj_section *s = &vector_at(o.sections, i);
        struct elf_shdr     h = {
            .type      = s->type,
            .flags     = s->flags,
            .size      = s->size,
            .addralign = s->align
        };
        (void) obj_file_section(&out, s->name, h, s->bytes.data);
    }

    uint64_t strtab_idx = obj_file_section(&out, ".strtab", (struct elf_shdr) {
        .type      = OBJ_SHT_STRTAB,
        .size      = strtab.count,
        .addralign = 1
    }, strtab.data);

    uint64_t symtab_idx = obj_file_section(&out, ".symtab", (struct elf_shdr) {
        .type      = OBJ_SHT_SYMTAB,
        .size      = symtab.count * sizeof (struct elf_sym),
        .link      = (uint32_t) strtab_idx,
        .info      = (uint32_t) first_global,
        .addralign = 8,
        .entsize   = sizeof (struct elf_sym)
    }, symtab.data);

    vector_foreach(o.sections, i) {
        struct obj_section *s    = &vector_at(o.sections, i);
        rela_vector_t       rela = {0};

        if (s->relocs.count == 0)
            continue;
        vector_foreach(s->relocs, j) {
            struct obj_reloc *r = &vector_at(s->relocs, j);
            struct elf_rela   e = {
                .off    = r->off,
                .info   = (sym_idx[r->sym] << 32) | r->type,
                .addend = r->addend
            };
            vector_push_back(rela, e);
        }

        snprintf(name, sizeof (name), ".rela%s", s->name);
        (void) obj_file_section(&out, name, (struct elf_shdr) {
            .type      = OBJ_SHT_RELA,
            .flags     = OBJ_SHF_INFO_LINK,
            .size      = rela.count * sizeof (struct elf_rela),
            .link      = (uint32_t) symtab_idx,
            .info      = (uint32_t) i + 1,
            .addralign = 8,
            .entsize   = sizeof (struct elf_rela)
        }, rela.data);
        vector_free(rela);
    }

    /* Names of sections include name of this one. */
    struct elf_shdr shstr = { .type = OBJ_SHT_STRTAB, .addralign = 1 };
    shstr.name_ptr = obj_strtab_put(&out.shstrtab, ".shstrtab");
    shstr.off      = out.pos;
    shstr.size     = out.shstrtab.count;
    obj_write(out.f, out.shstrtab.data, out.shstrtab.count, path);
    out.pos += out.shstrtab.count;
    vector_push_back(out.shdrs, shstr);

    static const uint8_t pad[8] = {0};
    fhdr.shoff    = obj_align_up(out.pos, 8);
    fhdr.shnum    = (uint16_t) out.shdrs.count;
    fhdr.shstrndx = (uint16_t) (out.shdrs.count - 1);
    obj_write(out.f, pad, fhdr.shoff - out.pos, path);
    obj_write(out.f, out.shdrs.data, out.shdrs.count * sizeof (struct elf_shdr), path);

    if (fseek(out.f, 0, SEEK_SET) != 0)
        weak_fatal_errno("Cannot write `%s`", path);
    obj_write(out.f, &fhdr, sizeof (fhdr), path);
    if (fclose(out.f) != 0)
        weak_fatal_errno("Cannot write `%s`", path);

    free(sym_idx);
    vector_free(out.shdrs);
    vector_free(out.shstrtab);
    vector_free(symtab);
    vector_free(strtab);
    obj_free(&o);
}

static const char *obj_reloc_name(uint32_t type)
{
    switch (type) {
    case OBJ_R_X86_64_64:            return "R_X86_64_64";
    case OBJ_R_X86_64_PC32:          return "R_X86_64_PC32";
    case OBJ_R_X86_64_PLT32:         return "R_X86_64_PLT32";
    case OBJ_R_X86_64_GOTTPOFF:      return "R_X86_64_GOTTPOFF";
    case OBJ_R_X86_64_REX_GOTPCRELX: return "R_X86_64_REX_GOTPCRELX";
    default:                         weak_unreachable("Unknown relocation");
    }
}

/* Code is generated as bytes, so they are printed as data:
   the source gives the same object, when it is assembled. */
void back_end_emit_asm(struct codegen_output *output, const char *path, const char *extra)
{
    struct obj  o = {0};
    FILE       *f = fopen(path, "w");

    if (!f)
        weak_fatal_errno("Cannot open `%s`", path);

    obj_collect(&o, output);

    vector_foreach(o.syms, i) {
        struct obj_sym *s = &vector_at(o.syms, i);
        if (s->bind == OBJ_STB_LOCAL)
            continue;
        fprintf(f, "\t%s \"%s\"\n", s->bind == OBJ_STB_WEAK ? ".weak" : ".globl", s->name);
        if (s->visibility == OBJ_STV_HIDDEN)
            fprintf(f, "\t.hidden \"%s\"\n", s->name);
    }

    vector_foreach(o.sections, i) {
        struct obj_section *s    = &vector_at(o.sections, i);
        const char         *type = s->type == OBJ_SHT_NOBITS     ? "nobits"
                                 : s->type == OBJ_SHT_INIT_ARRAY ? "init_array"
                                 : s->type == OBJ_SHT_FINI_ARRAY ? "fini_array"
                                 : s->type == OBJ_SHT_NOTE       ? "note"
                                 : "progbits";

        fprintf(f, "\n\t.section \"%s\",\"%s%s%s%s\",@%s\n", s->name,
                s->flags & OBJ_SHF_ALLOC     ? "a" : "",
                s->flags & OBJ_SHF_WRITE     ? "w" : "",
                s->flags & OBJ_SHF_EXECINSTR ? "x" : "",
                s->flags & OBJ_SHF_TLS       ? "T" : "", type);
        fprintf(f, "\t.balign %lu\n", s->align);
        fprintf(f, ".Lsection%lu:\n", (unsigned long) i);

        if (s->type == OBJ_SHT_NOBITS)
            fprintf(f, "\t.zero %lu\n", s->size);
        vector_foreach(s->bytes, b)
            fprintf(f, "%s%u%s", b % 16 ? "," : "\t.byte ", (uint8_t) vector_at(s->bytes, b),
                    b % 16 == 15 || b + 1 == s->bytes.count ? "\n" : "");

        vector_foreach(s->relocs, r) {
            struct obj_reloc *rel = &vector_at(s->relocs, r);
            fprintf(f, "\t.reloc .Lsection%lu+%lu, %s, \"%s\"%+ld\n", (unsigned long) i, rel->off,
                    obj_reloc_name(rel->type), vector_at(o.syms, rel->sym).name, rel->addend);
        }

        vector_foreach(o.syms, j) {
            struct obj_sym *sym = &vector_at(o.syms, j);
            if (sym->section != i + 1)
                continue;
            fprintf(f, "\t.type \"%s\", @%s\n", sym->name,
                    sym->type == OBJ_STT_FUNC ? "function" : sym->type == OBJ_STT_TLS ? "tls_object" : "object");
            fprintf(f, "\t.set \"%s\", .Lsection%lu+%lu\n", sym->name, (unsigned long) i, sym->value);
            fprintf(f, "\t.size \"%s\", %lu\n", sym->name, sym->size);
        }
    }

    fprintf(f, "\n%s", extra);

    if (fclose(f) != 0)
        weak_fatal_errno("Cannot write `%s`", path);
    obj_free(&o);
}
#else
void back_end_emit_object(unused struct codegen_output *output, unused const char *path)
{
    (void) obj_function_sections;
    (void) obj_data_sections;
    weak_fatal_error("Object files are supported only for x86-64");
}

void back_end_emit_asm(
    unused struct codegen_output *output,
    unused const char            *path,
    unused const char            *extra
) {
    weak_fatal_error("Assembler output is supported only for x86-64");
}
#endif
