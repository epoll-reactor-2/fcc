/* ir.h - Intermediate representation nodes.
 * Copyright (C) 2023 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_IR_H
#define WEAK_COMPILER_MIDDLE_END_IR_H

#include "front_end/lex/data_type.h"
#include "front_end/lex/tok_type.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/meta.h"
#include "middle_end/ir/type.h"
#include "util/compiler.h"
#include "util/vector.h"
#include <stdbool.h>
#include <stdint.h>

enum ir_type {
    IR_ALLOCA,
    IR_ALLOCA_ARRAY,
    /** Immediate value. */
    IR_IMM,
    /** Symbol. Used to refer to a variable. */
    IR_SYM,
    /** Store to variable or array operator. */
    IR_STORE,
    /** Binary operator.
        \note Unary operators such as ++ and -- are transformed
              to binary operator. */
    IR_BIN,
    /** Spill: store a hardware register to the stack slot of
        a variable. Inserted by the register allocator. */
    IR_PUSH,
    /** Reload: load the stack slot of a variable into a
        hardware register. Inserted by the register allocator. */
    IR_POP,
    /** Unconditional jump. */
    IR_JUMP,
    /** Conditional jump. */
    IR_COND,
    /** Return. */
    IR_RET,
    /** Structure member access. */
    IR_MEMBER,
    /** String literal. */
    IR_STRING,
    /** \note Code generator should store type declarations
              and refer to it in order to compute type
              size and member offsets. */
    IR_TYPE_DECL,
    IR_FN_DECL,
    IR_FN_CALL,
    IR_PHI,
    /** Address of global object. Used only as value
        of store to a pointer: `t0 = &name`. */
    IR_ADDR
};

/** Represents control flow graph (CFG) edges.
    1) CFG node can have up to 2 successors.
    2) CFG node can have various predecessors (> 2). */
struct ir_cfg {
    ir_vector_t     succs;
    ir_vector_t     preds;
};

enum {
    /** Special value used to indicate that `claimed_reg`
        is not suitable for given IR node.

        Set on every node by ir_node_init(). The register
        allocator (middle_end/ir/regalloc.h) replaces it with a
        virtual register number on the nodes it was able to keep
        in a register:
        - IR_ALLOCA        the home register of the variable;
        - IR_SYM           register holding the value at this
                           point of the program (either the home
                           register of the variable or a scratch
                           register filled by a preceding IR_POP);
        - IR_PUSH/IR_POP   register being spilled / reloaded.

        Nodes left at IR_NO_CLAIMED_REG refer to memory and are
        to be loaded/stored by the code generator itself. */
    IR_NO_CLAIMED_REG = 0xFFFF
};

/** Instruction index of a node which was not produced by the IR
    generator (spill and reload code), hence cannot be a branch
    target. */
#define IR_NO_INSTR_IDX ((uint64_t) -1)

/** This IR node designed to be able to represent
    Control Flow Graph (CFG). Each concrete IR node has
    pointer to the next statement in execution flow,
    if such needed.
   
    Each implemented IR node must have methods
    - ir_%name%_init(...)
    - ir_%name%_cleanup(...)
    .
   
    Important notice:
    1) IR list links are represented only in `next` pointer.
    2) Control flow links (jump targets, other CFG edges)
       are represented in
       - `next_else` in case of false branch of condition;
       - `*instr*->target` in case of specific instruction
         jump (ir_jump, ir_cond).
       - `prev` array. */
struct ir_node {
    enum ir_type        type;
    uint64_t            instr_idx;
    void               *ir;
    /** Immediate dominator. Used to compute dominator tree. */
    struct ir_node     *idom;
    /** Backward edges of dominator tree. Maximum 2 (binary tree property). */
    ir_vector_t         idom_back;
    /** Interval of preorder walk of the dominator tree, which root
        is `dom_root`: dominator's interval contains intervals of the
        dominated nodes. Valid when `dom_gen` is the generation of
        the dominator trees, see ir_dominates(). */
    uint64_t            dom_pre;
    uint64_t            dom_post;
    uint64_t            dom_gen;
    struct ir_node     *dom_root;
    /** For the root: `idom` and `idom_back` of the tree agree, so
        intervals answer dominance queries. */
    bool                dom_ok;
    /** Dominance frontier. */
    ir_vector_t         df;
    /** Number of basic block in CFG to which current node is associated. */
    uint64_t            cfg_block_no;

    /** Data dependence graph.
       
        This array shows, on which data operations
        this statement depends. */
    ir_vector_t         ddg_stmts;

    struct ir_node     *prev;
    struct ir_node     *next;

    struct ir_cfg       cfg;

    /** Meta information. Used for analysis
        and optimizations.
       
        If type is IR_META_UNKNOWN, there is no metadata for given
        node. */
    struct meta         meta;
    /** Used by register allocator. */
    int                 claimed_reg;
    int                 line_no;

    ir_vector_t         jump_refs;
};

/** All information contained about processed file.
    There will be added structure declarations, some
    attributes and other configuration. */
struct ir_unit {
    /** Linked list of function declarations. */
    struct ir_node *fn_decls;
    /** Linked list of functions, which are declared, but
        defined elsewhere (prototypes). They have no
        arguments and body, only type of result is used. */
    struct ir_node *fn_protos;
    /** Objects with static storage. */
    struct ir_global *globals;
    uint64_t          globals_count;
};

struct ir_alloca {
    enum data_type   dt;
    uint16_t         ptr_depth;
    /** This is index of an variable. Like
        D_T_INT %1.
        Alternatively, string names can be stored. */
    uint64_t         idx;
};

struct ir_alloca_array {
    enum data_type   dt;
    /** Possible multiple dimensions. */
    uint64_t         arity[16];
    uint64_t         arity_size;
    uint64_t         idx;
};

enum ir_imm_type {
    IMM_BOOL,  /**< Size = 1 byte. */
    IMM_CHAR,  /**< Size = 1 byte. */
    IMM_FLOAT, /**< Size = 8 bytes, binary64. */
    IMM_INT,   /**< Size = 4 bytes. */
    IMM_LONG   /**< Size = 8 bytes. Value, which does not fit into int. */
};

union ir_imm_val {
    bool    __bool;
    char    __char;
    double  __float;
    int32_t __int;
    int64_t __long;
};

struct ir_imm {
    enum ir_imm_type type;
    /** Immediate value. Used as argument of
        store or binary instructions. */
    union  ir_imm_val imm;
    struct type       type_info;
    /** Floating point immediate is passed to function as
        `float`, the value is rounded to it already. */
    bool              single;
};

struct ir_addr {
    /** Name of global object. */
    char *name;
};

/** Pointer in initial data of global object, which is
    resolved during linking: *(data + off) = &sym + addend. */
struct ir_global_reloc {
    uint64_t  off;
    char     *sym;
    int64_t   addend;
};

/** Object with static storage: global variable, static
    local or string literal. */
struct ir_global {
    char                   *name;
    uint64_t                size;
    uint64_t                align;
    /** Initial value of `size` bytes, NULL if zeroed. */
    uint8_t                *data;
    struct ir_global_reloc *relocs;
    uint64_t                relocs_count;
    /** Internal linkage. */
    bool                    is_static;
    /** Declared only, defined elsewhere. Has no data. */
    bool                    is_extern;
    /** Placed to read-only memory. */
    bool                    is_const;
    /** Thread-local: each thread has own copy, see TLS of System V ABI. */
    bool                    is_tls;
};

struct ir_string {
    /** Length in bytes. */
    uint64_t  len;
    /** Literal value. Ends with \0. */
    char     *imm;
};

struct ir_sym {
    /** Are we dereferencing pointer or not?
        *ptr. */
    bool        deref;
    /** Are we taking address of a variable?
        &ptr. */
    bool        addr_of;
    uint64_t    idx;
    uint64_t    ssa_idx;
    struct type type_info;
};

struct ir_store {
    /** Accepted types:
        - ir_sym */
    struct ir_node *idx;
    /** Accepted types:
        - ir_imm
        - ir_sym
        - ir_bin */
    struct ir_node *body;
};

struct ir_bin {
    /** Allowed body for binary instruction:
        - var op var
        - var op imm
        - imm op var
        - imm op imm
       
        \note: There is no unary operators.
               They can be expressed through binary ones. */
    enum token_type  op;
    struct ir_node  *lhs;
    struct ir_node  *rhs;
    struct ir_node  *parent;
};

/** Spill. Stores \c reg to the stack slot of the variable
    \c sym_idx.

    \note `reg` is a virtual register number, exactly as
          `ir_node::claimed_reg`. */
struct ir_push {
    int      reg;
    uint64_t sym_idx;
    /** Floating point register class. */
    bool     is_float;
};

/** Reload. Loads the stack slot of the variable \c sym_idx
    into \c reg. */
struct ir_pop {
    int      reg;
    uint64_t sym_idx;
    bool     is_float;
};

struct ir_jump {
    /** Instruction index where to jump. */
    uint64_t         idx;
    /** Pointer to node at given \c idx. */
    struct ir_node  *target;
};

struct ir_cond {
    /** Condition. Requires binary operator as
        operand. In case of expressions like
          if (x)
        it should looks like
          if cmpneq x, 0.
        Requires only binary IR instruction. */
    struct ir_node  *cond;
    /** Instruction index where to jump. */
    uint64_t         goto_label;
    /** Pointer to node at given \c goto_label. */
    struct ir_node  *target;
};

struct ir_ret {
    bool is_void;
    /** Accepted values:
        - symbol (variable index),
        - immediate value. */
    struct ir_node *body;
};

struct ir_member {
    /** This looks like
        struct x {
            int a;
            int b;
        }
       
        %1 = allocation of x
        %1.0 = x.a
        %1.1 = x.b */
    uint64_t idx;
    uint64_t field_idx;
};

struct ir_type_decl {
    const char *name;
    /** Accepted values:
        - struct ir_alloca (primitive type),
        - struct ir_type_decl_t (compound type, nested). */
    struct ir_node *decls;
};

struct ir_fn_decl {
    enum data_type   ret_type;
    uint64_t         ptr_depth;
    /** Name instead of index required though
        (to be able to view something at all in assembly file). */
    char            *name;
    /** Accepted values:
        - struct ir_alloca (primitive type),
        - struct ir_type_decl_t (compound type, nested). */
    struct ir_node  *args;
    struct ir_node  *body;
    /** Internal linkage. */
    bool             is_static;
    /** Parameter list ends with `...`: argument registers are
        saved to the frame, see IR_VA_REGS. */
    bool             variadic;
};

/** Addresses, which variadic function reads its variable
    arguments from: saved argument registers and arguments
    passed on stack after named ones. Used as names of
    struct ir_addr. */
#define IR_VA_REGS  "__fcc_va_regs"
#define IR_VA_STACK "__fcc_va_stack"

/** Place of stack, where return address of function is. */
#define IR_RET_ADDR "__fcc_ret_addr"

struct ir_fn_call {
    /** Empty for call through pointer to function, then
        the first argument is the called pointer. */
    char            *name;
    /** Accepted values:
        - struct ir_sym,
        - struct ir_imm.
        Correct argument types is code generator responsibility. */
    struct ir_node  *args;
    struct type      type_info;
    /** Called function is variadic, arguments starting from
        `named_args` are variable ones. */
    bool             variadic;
    uint32_t         named_args;
};

/** Symbol version which is not defined on a given control
    flow path (e.g. an operand of a phi node coming from a
    predecessor where the symbol was never assigned). */
#define IR_NO_SSA_IDX ((uint64_t) -1)

struct ir_phi_arg {
    /** Instruction index of the control flow predecessor this
        operand comes from. */
    uint64_t         instr_idx;
    /** Version of the symbol which is live at the end of that
        predecessor, or IR_NO_SSA_IDX if the symbol is not
        defined on this path. */
    uint64_t         ssa_idx;
};

struct ir_phi {
    uint64_t          sym_idx;
    uint64_t          ssa_idx;
    /** One operand per control flow predecessor of the join point. */
    uint64_t           args_count;
    struct ir_phi_arg *args;
};

void ir_reset_state();

wur struct ir_node *ir_node_init(enum ir_type type, void *ir);
wur struct ir_node *ir_alloca_init(enum data_type dt, uint16_t ptr_depth, uint64_t idx);
wur struct ir_node *ir_alloca_array_init(
    enum data_type  dt,
    uint64_t       *enclosure_lvls,
    uint64_t        enclosure_lvls_size,
    uint64_t        idx
);

wur struct ir_node *ir_imm_bool_init(bool imm);
wur struct ir_node *ir_imm_char_init(char imm);
wur struct ir_node *ir_imm_float_init(double imm);
wur struct ir_node *ir_imm_int_init(uint64_t imm);
wur struct ir_node *ir_imm_long_init(int64_t imm);
wur struct ir_node *ir_string_init(uint64_t len, char *imm);
wur struct ir_node *ir_addr_init(char *name);

wur struct ir_node *ir_sym_init(uint64_t idx);
wur struct ir_node *ir_sym_ptr_init(uint64_t idx);

wur struct ir_node *ir_store_init(struct ir_node *idx, struct ir_node *body);
wur struct ir_node *ir_store_sym_init(uint64_t idx, struct ir_node *body);

wur struct ir_node *ir_push_init(int reg, uint64_t sym_idx, bool is_float);
wur struct ir_node *ir_pop_init(int reg, uint64_t sym_idx, bool is_float);

wur struct ir_node *ir_bin_init(enum token_type op, struct ir_node *lhs, struct ir_node *rhs);
wur struct ir_node *ir_jump_init(uint64_t idx);
wur struct ir_node *ir_cond_init(struct ir_node *cond, uint64_t goto_label);
wur struct ir_node *ir_ret_init(struct ir_node *body);
wur struct ir_node *ir_member_init(uint64_t idx, uint64_t field_idx);
wur struct ir_node *ir_type_decl_init(const char *name, struct ir_node *decls);
wur struct ir_node *ir_fn_decl_init(
    enum data_type  ret_type,
    uint64_t        ptr_depth,
    char           *name,
    struct ir_node *args,
    struct ir_node *body
);
wur struct ir_node *ir_fn_call_init(char *name, struct ir_node *args);

wur struct ir_node *ir_phi_init(
    uint64_t  sym_idx,
    uint64_t *preds,
    uint64_t  preds_count
);

void ir_node_cleanup(struct ir_node *ir);
void ir_unit_cleanup(struct ir_unit *ir);

#endif // WEAK_COMPILER_MIDDLE_END_IR_H