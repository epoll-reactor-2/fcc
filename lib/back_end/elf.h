/* elf.h - ELF header generator.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_ELF_H
#define WEAK_COMPILER_BACKEND_ELF_H

#include <stdint.h>
#include "util/compiler.h"
#include "util/hashmap.h"
#include "util/vector.h"

/* All this code (as whole project) written for fun.
   Be a normal person. Use libelf.

   Notice: defined below structures matches alignment and
           field sizes in ELF header. User can copy whole
           structure into a file. */

#define EI_NIDENT             16

struct packed elf_fhdr {
    /* ELF magic header */
    uint8_t ident[EI_NIDENT];
    /* Object file type. */
    uint16_t type;
    /* ISA. */
    uint16_t machine;
    /* Another byte for ELF version... */
    uint32_t version;
    /* Address of program entry point.
       Virtual address to which the system first transfers control,
       thus starting the process. */
    uint64_t entry;
    /* Program header table start. It follows
        this header immediatly. */
    uint64_t phoff;
    /* Points to the start of the section header table. */
    uint64_t shoff;
    /* Some other flags. */
    uint32_t flags;
    /* Size of this header. Normally is 64 bytes. */
    uint16_t ehsize;
    /* Size of a program header table entry. */
    uint16_t phentsize;
    /* Number of entries in the program header table. */
    uint16_t phnum;
    /* Section header table size. */
    uint16_t shentsize;
    /* Number of entries in the section header table. */
    uint16_t shnum;
    /* Index of the section header table entry that contains the section names. */
    uint16_t shstrndx;
};

struct packed elf_phdr {
    /* Type of the segment. */
    uint32_t type;
    /* Flags (R, W or X) */
    uint32_t flags;
    /* Offset to a segment in file. */
    uint64_t off;
    /* Virtual address of the segment in memory. */
    uint64_t vaddr;
    /* Unused, I guess. */
    uint64_t paddr;
    /* Size in bytes of the segment in the file image. May be 0. */
    uint64_t filesz;
    /* Size in bytes of the segment in memory. May be 0. */
    uint64_t memsz;
    /* Unused now. */
    uint64_t align;
};

struct packed elf_shdr {
    /* An offset to a string in the .shstrtab section
       that represents the name of this section. */
    uint32_t name_ptr;
    /* Type of this header. */
    uint32_t type;
    /* Section attributes. */
    uint64_t flags;
    /* Virtual address of the section in memory, for sections that are loaded. */
    uint64_t addr;
    /* Offset of the section in the file image. */
    uint64_t off;
    /* Size in bytes of the section in the file image. May be 0. */
    uint64_t size;
    /* Contains the section index of an associated section. */
    uint32_t link;
    /* Contains extra information about the section. */
    uint32_t info;
    /* Contains the required alignment of the section. This field must be a power of two. */
    uint64_t addralign;
    /* Contains the size, in bytes, of each entry, for sections that
       contain fixed-size entries. Otherwise, this field contains zero. */
    uint64_t entsize;
};

struct packed elf_sym {
    /* An offset to a string in the .shstrtab section
       that represents the name of this section. */
    uint32_t name;
    /* The symbol's type and binding attributes. */
    uint8_t  info;
    /* A symbol's visibility. */
    uint8_t  other;
    /* Every symbol table entry is defined in relation to
       some section. This member holds the relevant section
       header table index. */
    uint16_t shndx;
    /* The value of the associated symbol. The value can be
       an absolute value or an address, depending on the
       context. */
    uint64_t value;
    /* Unused now. */
    uint64_t size;
};

typedef vector_t(uint8_t) instr_vector_t;

struct elf_section {
    char           name[128];
    uint64_t       size;
    instr_vector_t instrs;
};

struct elf_symtab_entry {
    char           name[128];
    uint64_t       off;
};

typedef vector_t(struct elf_symtab_entry) symtab_vector_t;
typedef vector_t(struct elf_section) section_vector_t;

struct codegen_output {
    hashmap_t             fn_offsets;
    instr_vector_t        instrs;
    section_vector_t      sections;
    symtab_vector_t       symtab;
};

struct elf_entry {
    const char *filename;
    struct codegen_output
                output;
};

void elf_init_section(
    struct codegen_output *output,
    const char            *section,
    uint64_t               size
);

void elf_init_symtab(
    struct codegen_output *output,
    uint64_t               syms_cnt
);

instr_vector_t *elf_lookup_section(
    struct codegen_output *output,
    const char            *section
);

void elf_init(struct elf_entry *e);
void elf_exit(struct elf_entry *e);

#endif // WEAK_COMPILER_BACKEND_ELF_H