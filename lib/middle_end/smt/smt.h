/* smt.h - Translation validation of optimizations with an SMT solver.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_SMT_SMT_H
#define WEAK_COMPILER_MIDDLE_END_SMT_SMT_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

/* An optimization is not proved correct once and for all. Instead the
   function is modeled before and after each change of the IR

       struct smt_model before = {0};
       struct smt_model after  = {0};

       smt_build(decl, &before);
       any_optimization(decl);
       smt_build(decl, &after);
       smt_verify(&before, &after);

       smt_free(&before);
       smt_free(&after);

   or, for a pass over the whole unit, in one call:

       smt_verify_pass(ir, any_optimization, "name");

   A solver is asked for an input, on which the functions differ: the
   returned value is not the same, or only the new code traps. Nothing
   has to be known about the optimization.

   Semantics are those of the x86_64 back end. Values are 64-bit
   registers, extended according to the signedness of their type and
   truncated by stores. The shift amount is taken modulo 64. Only
   division by zero traps. SSA versions and phi nodes are ignored.

   Modeled are `bool`, integer types, `float` and pointers. Memory is
   an array of bytes, its final contents must be the same, as well as
   the returned value. Loads never trap, so a load which a pass adds
   on some path is not reported. Pointers and addresses of globals may
   alias in any way.

   Local arrays and locals whose address is taken live in that memory
   at symbolic bases `|&Lidx|`. A use of an array name is its base
   address. A call may do anything: it changes all of memory, and its
   result depends on the calls made before and on the memory. Both
   sides must make the same calls in the same order, with the same
   arguments and memory. Removing or merging calls is refuted, even
   if the callee happens to be pure. Float values are IEEE-754
   bit patterns in the low 32 bits of a register; arithmetic,
   comparisons and conversions are IEEE-754 single precision, as done
   by SSE. All NaNs produced by arithmetic have the same pattern.
   `fp.to_ieee_bv` is used, which is an extension of z3.
   Aggregates by value make the result SMT_UNSUPPORTED, never
   SMT_PROVED.

   Loops are unrolled: a loop may jump back `bound` times. If some
   input needs more, the result is at most SMT_BOUNDED, which says
   nothing about such inputs. In particular an error, which shows only
   after many iterations (an overflow in a closed form), is not found.

   Verification is enabled by smt_verify_enable(), or by environment:

       FCC_VERIFY=1        verify, report to stderr;
       FCC_VERIFY=strict   also abort on a counterexample;
       FCC_SMT_BOUND       loop bound, 8 by default;
       FCC_SMT_SOLVER      solver command, "z3 -T:10" by default. The
                           query file name is appended;
       FCC_SMT_DIR         directory to keep the queries in. */

enum smt_result {
    /** No input on which the functions differ. */
    SMT_PROVED,
    /** No such input among those within the loop bound. */
    SMT_BOUNDED,
    /** Counterexample found. */
    SMT_REFUTED,
    /** Solver gave up (timeout), or no input is within the bound. */
    SMT_UNKNOWN,
    /** Code which is not modeled. */
    SMT_UNSUPPORTED,
    /** Solver could not be run. */
    SMT_NO_SOLVER
};

struct smt_stats {
    uint64_t proved;
    uint64_t bounded;
    uint64_t refuted;
    uint64_t unknown;
    uint64_t unsupported;
    uint64_t no_solver;
    /** Models were identical, the solver was not asked. */
    uint64_t unchanged;
};

#define SMT_TERM_SIZE 24

/** Meaning of a function. Does not refer to the IR, which may be
    changed or destroyed after smt_build(). */
struct smt_model {
    /** Function name. */
    char       *name;
    /** Optional, shown in reports. */
    const char *pass;
    /** SMT-LIB definitions. '@' stands for the side of the query. */
    char       *defs;
    /** Why the code is not modeled, NULL if it is. */
    char       *unsupported;
    /** Values the function reads: arguments and variables, which are
        read before any store. */
    uint64_t   *inputs;
    uint64_t    inputs_count;
    /** Names of global objects and local bases, whose address is taken. */
    char      **addrs;
    uint64_t    addrs_count;
    /** Uninterpreted functions used for calls. */
    char      **ufs;
    uint32_t   *uf_arities;
    uint64_t    ufs_count;
    /** Memory is read or written. */
    bool        memory;
    /** Floating point theory is used. */
    bool        fp;
    /** Returned value. */
    char        ret[SMT_TERM_SIZE];
    /** The function traps. */
    char        trap[SMT_TERM_SIZE];
    /** Some loop needs more iterations than the bound. */
    char        cut[SMT_TERM_SIZE];
    /** Memory on return. */
    char        mem[SMT_TERM_SIZE];
    /** History of calls on return. */
    char        trace[SMT_TERM_SIZE];
};

struct ir_fn_decl;
struct ir_unit;

/** \return 0 if the function is not modeled. The model is to be
    released with smt_free() in any case. */
bool smt_build(struct ir_fn_decl *decl, struct smt_model *smt);
void smt_free(struct smt_model *smt);

/** Check that `after` does what `before` does, and print the result. */
enum smt_result smt_verify(const struct smt_model *before, const struct smt_model *after);

/** Run `pass`, then verify each function of the unit, if verification
    is enabled. Otherwise only run `pass`. */
void smt_verify_pass(struct ir_unit *ir, void (*pass)(struct ir_unit *), const char *name);

/** Is verification on? Reads the environment on the first call. */
bool smt_verify_enabled(void);
void smt_verify_enable(bool on);
/** Abort on a counterexample. */
void smt_verify_strict(bool on);
/** Loop bound, used by smt_build(). */
void smt_verify_bound(uint64_t bound);
/** Where reports go, NULL for nowhere. stderr by default. */
void smt_verify_report_to(FILE *stream);
/** Solver command, the query file is appended to it. */
void smt_verify_solver(const char *cmd);
/** Directory to keep queries in, NULL to remove them after use. */
void smt_verify_dump_dir(const char *dir);
/** Results of all proofs since the last reset. */
struct smt_stats smt_verify_stats(void);
void smt_verify_stats_reset(void);
const char *smt_result_str(enum smt_result r);

#endif // WEAK_COMPILER_MIDDLE_END_SMT_SMT_H
