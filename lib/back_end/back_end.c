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
#include "util/diagnostic.h"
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
/* Sections of object file, in order of section headers. */
enum {
    OBJ_SEC_NULL,
    OBJ_SEC_TEXT,
    OBJ_SEC_RELA_TEXT,
    OBJ_SEC_DATA,
    OBJ_SEC_RELA_DATA,
    OBJ_SEC_RODATA,
    OBJ_SEC_BSS,
    OBJ_SEC_TDATA,
    OBJ_SEC_TBSS,
    OBJ_SEC_SYMTAB,
    OBJ_SEC_STRTAB,
    OBJ_SEC_NOTE_STACK,
    OBJ_SEC_SHSTRTAB,
    OBJ_SEC_TOTAL
};

#define OBJ_SHT_PROGBITS           1
#define OBJ_SHT_SYMTAB             2
#define OBJ_SHT_STRTAB             3
#define OBJ_SHT_RELA               4
#define OBJ_SHT_NOBITS             8
#define OBJ_SHF_WRITE              (1 << 0)
#define OBJ_SHF_ALLOC              (1 << 1)
#define OBJ_SHF_EXECINSTR          (1 << 2)
#define OBJ_SHF_INFO_LINK          (1 << 6)
#define OBJ_SHF_TLS                (1 << 10)
#define OBJ_STB_LOCAL              0
#define OBJ_STB_GLOBAL             1
#define OBJ_STT_NOTYPE             0
#define OBJ_STT_OBJECT             1
#define OBJ_STT_FUNC               2
#define OBJ_STT_TLS                6
#define OBJ_R_X86_64_64            1
#define OBJ_R_X86_64_PC32          2
#define OBJ_R_X86_64_PLT32         4
#define OBJ_R_X86_64_GOTTPOFF      22
#define OBJ_R_X86_64_REX_GOTPCRELX 42

struct packed elf_rela {
    uint64_t off;
    uint64_t info;
    int64_t  addend;
};

typedef vector_t(char) byte_vector_t;

/* Symbol, which is collected before symbol table is made,
   since local symbols go first. */
struct obj_sym {
    const char *name;
    bool        local;
    uint8_t     type;
    uint16_t    shndx;
    uint64_t    value;
    uint64_t    size;
};

typedef vector_t(struct obj_sym) obj_sym_vector_t;

static uint32_t obj_strtab_put(byte_vector_t *tab, const char *s)
{
    uint32_t off = tab->count;
    for (; *s; ++s)
        vector_push_back(*tab, *s);
    vector_push_back(*tab, '\0');
    return off;
}

static int obj_sym_cmp(const void *l, const void *r)
{
    const struct elf_symtab_entry *a = l;
    const struct elf_symtab_entry *b = r;
    return a->off < b->off ? -1 : a->off > b->off;
}

static void obj_write(FILE *f, const void *data, uint64_t size, const char *path)
{
    if (size > 0 && fwrite(data, 1, size, f) != size)
        weak_fatal_errno("Cannot write `%s`", path);
}

static uint64_t obj_align(FILE *f, uint64_t pos, uint64_t align, const char *path)
{
    static const uint8_t zero[16] = {0};
    uint64_t pad = (align - pos % align) % align;
    obj_write(f, zero, pad, path);
    return pos + pad;
}

static int64_t obj_sym_find(obj_sym_vector_t *syms, const char *name)
{
    vector_foreach(*syms, i)
        if (!strcmp(vector_at(*syms, i).name, name))
            return (int64_t) i;
    return -1;
}

/* Index of symbol, which is added as undefined, if it is not
   defined in the unit. */
static uint64_t obj_sym_ref(obj_sym_vector_t *syms, const char *name)
{
    int64_t idx = obj_sym_find(syms, name);
    if (idx >= 0)
        return (uint64_t) idx;

    struct obj_sym s = { .name = name, .type = OBJ_STT_NOTYPE };
    vector_push_back(*syms, s);
    return syms->count - 1;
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

void back_end_emit_object(struct codegen_output *output, const char *path)
{
#if defined CONFIG_USE_BACKEND_X86_64
    const struct ir_unit           *unit        = back_end_last_unit();
    uint64_t                        relocs_count = 0;
    const struct back_end_reloc    *relocs       = back_end_relocs(&relocs_count);
    uint64_t                        refs_count   = 0;
    const struct back_end_data_ref *refs         = back_end_data_refs(&refs_count);
    uint64_t                        text_size    = output->instrs.count;
    uint64_t                        fns          = output->symtab.count;
    struct elf_symtab_entry        *defined      = calloc(fns + 1, sizeof (*defined));
    obj_sym_vector_t                syms         = {0};
    byte_vector_t                   data         = {0};
    byte_vector_t                   rodata       = {0};
    uint64_t                        bss_size     = 0;
    /* Initial image of thread-local objects, and the zeroed ones. */
    byte_vector_t                   tdata        = {0};
    uint64_t                        tbss_size    = 0;
    uint64_t                        globals      = unit ? unit->globals_count : 0;
    uint64_t                       *global_off   = calloc(globals + 1, sizeof (uint64_t));

    /* Functions, sorted by offset to know their sizes. */
    memcpy(defined, output->symtab.data, fns * sizeof (*defined));
    qsort(defined, fns, sizeof (*defined), obj_sym_cmp);

    struct obj_sym null_sym = { .name = "" };
    vector_push_back(syms, null_sym);

    for (uint64_t i = 0; i < fns; ++i) {
        uint64_t end = i + 1 < fns ? defined[i + 1].off : text_size;
        struct obj_sym s = {
            .name  = defined[i].name,
            .local = obj_fn_is_static(unit, defined[i].name),
            .type  = OBJ_STT_FUNC,
            .shndx = OBJ_SEC_TEXT,
            .value = defined[i].off,
            .size  = end - defined[i].off
        };
        vector_push_back(syms, s);
    }

    /* Objects with static storage: initialized ones to .data or
       .rodata, zeroed ones to .bss. */
    for (uint64_t i = 0; i < globals; ++i) {
        struct ir_global *g     = &unit->globals[i];
        uint64_t          align = g->align > 0 ? g->align : 1;

        if (g->is_extern)
            continue;

        struct obj_sym s = {
            .name  = g->name,
            .local = g->is_static,
            .type  = OBJ_STT_OBJECT,
            .size  = g->size
        };

        /* Value of thread-local symbol is offset in TLS template. */
        if (g->is_tls) {
            s.type = OBJ_STT_TLS;
            if (g->relocs_count > 0)
                weak_fatal_error("Thread-local `%s` initialized with address is not supported", g->name);
            if (!g->data) {
                tbss_size = (tbss_size + align - 1) / align * align;
                s.shndx = OBJ_SEC_TBSS;
                s.value = tbss_size;
                tbss_size += g->size;
            } else {
                while (tdata.count % align)
                    vector_push_back(tdata, 0);
                s.shndx = OBJ_SEC_TDATA;
                s.value = tdata.count;
                for (uint64_t b = 0; b < g->size; ++b)
                    vector_push_back(tdata, (char) g->data[b]);
            }
            global_off[i] = s.value;
            vector_push_back(syms, s);
            continue;
        }

        if (!g->data) {
            bss_size = (bss_size + align - 1) / align * align;
            s.shndx = OBJ_SEC_BSS;
            s.value = bss_size;
            bss_size += g->size;
        } else {
            byte_vector_t *sec = g->is_const && g->relocs_count == 0 ? &rodata : &data;
            while (sec->count % align)
                vector_push_back(*sec, 0);
            s.shndx = sec == &rodata ? OBJ_SEC_RODATA : OBJ_SEC_DATA;
            s.value = sec->count;
            for (uint64_t b = 0; b < g->size; ++b)
                vector_push_back(*sec, (char) g->data[b]);
        }

        global_off[i] = s.value;
        vector_push_back(syms, s);
    }

    /* Local symbols go first in symbol table (stable order). */
    obj_sym_vector_t sorted = {0};
    vector_push_back(sorted, vector_at(syms, 0));
    for (int pass = 0; pass < 2; ++pass)
        for (uint64_t i = 1; i < syms.count; ++i)
            if (vector_at(syms, i).local == (pass == 0))
                vector_push_back(sorted, vector_at(syms, i));
    vector_free(syms);
    syms = sorted;

    uint64_t first_global = 1;
    while (first_global < syms.count && vector_at(syms, first_global).local)
        ++first_global;

    /* Relocations. Undefined symbols are added to the end, they
       are global. */
    vector_t(struct elf_rela) rela_text = {0};
    vector_t(struct elf_rela) rela_data = {0};

    for (uint64_t i = 0; i < relocs_count; ++i) {
        struct elf_rela r = {
            .off    = relocs[i].off,
            .info   = (obj_sym_ref(&syms, relocs[i].sym) << 32) | OBJ_R_X86_64_PLT32,
            .addend = relocs[i].addend
        };
        vector_push_back(rela_text, r);
    }

    for (uint64_t i = 0; i < refs_count; ++i) {
        uint64_t sym  = obj_sym_ref(&syms, refs[i].sym);
        uint64_t type = refs[i].tls ? OBJ_R_X86_64_GOTTPOFF
                      : refs[i].got ? OBJ_R_X86_64_REX_GOTPCRELX
                      : OBJ_R_X86_64_PC32;

        /* Undefined thread-local symbol is TLS too. */
        if (refs[i].tls)
            vector_at(syms, sym).type = OBJ_STT_TLS;

        struct elf_rela r = {
            .off    = refs[i].off,
            .info   = (sym << 32) | type,
            .addend = -4
        };
        vector_push_back(rela_text, r);
    }

    for (uint64_t i = 0; i < globals; ++i) {
        struct ir_global *g = &unit->globals[i];
        for (uint64_t j = 0; j < g->relocs_count; ++j) {
            struct elf_rela r = {
                .off    = global_off[i] + g->relocs[j].off,
                .info   = (obj_sym_ref(&syms, g->relocs[j].sym) << 32) | OBJ_R_X86_64_64,
                .addend = g->relocs[j].addend
            };
            vector_push_back(rela_data, r);
        }
    }

    /* Declared objects, which are not used, are not symbols:
       headers declare much more than a unit needs, like
       `signgam` of <math.h>, which is not in libc. Used ones
       became undefined symbols with their relocations. */

    free(global_off);

    /* Symbol table. */
    vector_t(struct elf_sym) symtab = {0};
    byte_vector_t            strtab = {0};

    vector_push_back(strtab, '\0');
    vector_foreach(syms, i) {
        struct obj_sym *s = &vector_at(syms, i);
        struct elf_sym  e = {
            .name  = i == 0 ? 0 : obj_strtab_put(&strtab, s->name),
            .info  = i == 0 ? 0 : (uint8_t) (((s->local ? OBJ_STB_LOCAL : OBJ_STB_GLOBAL) << 4) | s->type),
            .shndx = s->shndx,
            .value = s->value,
            .size  = s->size
        };
        vector_push_back(symtab, e);
    }

    /* Section names. */
    static const char *names[OBJ_SEC_TOTAL] = {
        "", ".text", ".rela.text", ".data", ".rela.data", ".rodata",
        ".bss", ".tdata", ".tbss", ".symtab", ".strtab", ".note.GNU-stack", ".shstrtab"
    };
    byte_vector_t shstrtab = {0};
    uint32_t      name_off[OBJ_SEC_TOTAL] = {0};
    for (int i = 0; i < OBJ_SEC_TOTAL; ++i)
        name_off[i] = obj_strtab_put(&shstrtab, names[i]);

    FILE *f = fopen(path, "wb");
    if (!f)
        weak_fatal_errno("Cannot open `%s`", path);

    struct elf_fhdr fhdr = {
        .ident     = { 0x7F, 'E', 'L', 'F', /*64-bit=*/2, /*LE=*/1, /*version=*/1, /*SysV=*/0 },
        .type      = /*ET_REL=*/1,
        .machine   = /*x86-64=*/0x3E,
        .version   = 1,
        .ehsize    = sizeof (struct elf_fhdr),
        .shentsize = sizeof (struct elf_shdr),
        .shnum     = OBJ_SEC_TOTAL,
        .shstrndx  = OBJ_SEC_SHSTRTAB
    };
    struct elf_shdr shdr[OBJ_SEC_TOTAL] = {0};
    uint64_t        pos = sizeof (fhdr);

    /* Header is written last, when offsets are known. */
    obj_write(f, &fhdr, sizeof (fhdr), path);

#define OBJ_SECTION(idx_, data_, size_, align_)                     \
    do {                                                            \
        pos = obj_align(f, pos, (align_), path);                    \
        shdr[idx_].off = pos;                                       \
        shdr[idx_].size = (size_);                                  \
        shdr[idx_].addralign = (align_);                            \
        obj_write(f, (data_), (size_), path);                       \
        pos += (size_);                                             \
    } while (0)

    OBJ_SECTION(OBJ_SEC_TEXT,       output->instrs.data, text_size, 16);
    OBJ_SECTION(OBJ_SEC_RELA_TEXT,  rela_text.data,      rela_text.count * sizeof (struct elf_rela), 8);
    OBJ_SECTION(OBJ_SEC_DATA,       data.data,           data.count, 16);
    OBJ_SECTION(OBJ_SEC_RELA_DATA,  rela_data.data,      rela_data.count * sizeof (struct elf_rela), 8);
    OBJ_SECTION(OBJ_SEC_RODATA,     rodata.data,         rodata.count, 16);
    /* No bytes in file. */
    shdr[OBJ_SEC_BSS].off = pos;
    shdr[OBJ_SEC_BSS].size = bss_size;
    shdr[OBJ_SEC_BSS].addralign = 16;
    OBJ_SECTION(OBJ_SEC_TDATA,      tdata.data,          tdata.count, 16);
    /* No bytes in file. */
    shdr[OBJ_SEC_TBSS].off = pos;
    shdr[OBJ_SEC_TBSS].size = tbss_size;
    shdr[OBJ_SEC_TBSS].addralign = 16;
    OBJ_SECTION(OBJ_SEC_SYMTAB,     symtab.data,         symtab.count * sizeof (struct elf_sym), 8);
    OBJ_SECTION(OBJ_SEC_STRTAB,     strtab.data,         strtab.count, 1);
    OBJ_SECTION(OBJ_SEC_NOTE_STACK, NULL,                0, 1);
    OBJ_SECTION(OBJ_SEC_SHSTRTAB,   shstrtab.data,       shstrtab.count, 1);

#undef OBJ_SECTION

    for (int i = 0; i < OBJ_SEC_TOTAL; ++i)
        shdr[i].name_ptr = name_off[i];

    shdr[OBJ_SEC_TEXT].type         = OBJ_SHT_PROGBITS;
    shdr[OBJ_SEC_TEXT].flags        = OBJ_SHF_ALLOC | OBJ_SHF_EXECINSTR;

    shdr[OBJ_SEC_RELA_TEXT].type    = OBJ_SHT_RELA;
    shdr[OBJ_SEC_RELA_TEXT].flags   = OBJ_SHF_INFO_LINK;
    shdr[OBJ_SEC_RELA_TEXT].link    = OBJ_SEC_SYMTAB;
    shdr[OBJ_SEC_RELA_TEXT].info    = OBJ_SEC_TEXT;
    shdr[OBJ_SEC_RELA_TEXT].entsize = sizeof (struct elf_rela);

    shdr[OBJ_SEC_DATA].type         = OBJ_SHT_PROGBITS;
    shdr[OBJ_SEC_DATA].flags        = OBJ_SHF_ALLOC | OBJ_SHF_WRITE;

    shdr[OBJ_SEC_RELA_DATA].type    = OBJ_SHT_RELA;
    shdr[OBJ_SEC_RELA_DATA].flags   = OBJ_SHF_INFO_LINK;
    shdr[OBJ_SEC_RELA_DATA].link    = OBJ_SEC_SYMTAB;
    shdr[OBJ_SEC_RELA_DATA].info    = OBJ_SEC_DATA;
    shdr[OBJ_SEC_RELA_DATA].entsize = sizeof (struct elf_rela);

    shdr[OBJ_SEC_RODATA].type       = OBJ_SHT_PROGBITS;
    shdr[OBJ_SEC_RODATA].flags      = OBJ_SHF_ALLOC;

    shdr[OBJ_SEC_BSS].type          = OBJ_SHT_NOBITS;
    shdr[OBJ_SEC_BSS].flags         = OBJ_SHF_ALLOC | OBJ_SHF_WRITE;

    shdr[OBJ_SEC_TDATA].type        = OBJ_SHT_PROGBITS;
    shdr[OBJ_SEC_TDATA].flags       = OBJ_SHF_ALLOC | OBJ_SHF_WRITE | OBJ_SHF_TLS;

    shdr[OBJ_SEC_TBSS].type         = OBJ_SHT_NOBITS;
    shdr[OBJ_SEC_TBSS].flags        = OBJ_SHF_ALLOC | OBJ_SHF_WRITE | OBJ_SHF_TLS;

    shdr[OBJ_SEC_SYMTAB].type       = OBJ_SHT_SYMTAB;
    shdr[OBJ_SEC_SYMTAB].link       = OBJ_SEC_STRTAB;
    /* Index of the first global symbol. */
    shdr[OBJ_SEC_SYMTAB].info       = first_global;
    shdr[OBJ_SEC_SYMTAB].entsize    = sizeof (struct elf_sym);

    shdr[OBJ_SEC_STRTAB].type       = OBJ_SHT_STRTAB;
    shdr[OBJ_SEC_NOTE_STACK].type   = OBJ_SHT_PROGBITS;
    shdr[OBJ_SEC_SHSTRTAB].type     = OBJ_SHT_STRTAB;

    pos = obj_align(f, pos, 8, path);
    fhdr.shoff = pos;
    obj_write(f, shdr, sizeof (shdr), path);

    if (fseek(f, 0, SEEK_SET) != 0)
        weak_fatal_errno("Cannot write `%s`", path);
    obj_write(f, &fhdr, sizeof (fhdr), path);

    if (fclose(f) != 0)
        weak_fatal_errno("Cannot write `%s`", path);

    /* Names of functions point there. */
    free(defined);
    vector_free(syms);
    vector_free(symtab);
    vector_free(rela_text);
    vector_free(rela_data);
    vector_free(data);
    vector_free(rodata);
    vector_free(tdata);
    vector_free(strtab);
    vector_free(shstrtab);
#else
    (void) output;
    (void) path;
    weak_fatal_error("Object files are supported only for x86-64");
#endif
}
