/* smt.h - Translation validation of optimizations with an SMT solver.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_VERIFY_SMT_H
#define WEAK_COMPILER_MIDDLE_END_VERIFY_SMT_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

/* An optimization is not proved correct once and for all. Instead,
   each time it changes the IR, the code before and after the change
   is translated to SMT-LIB (theory of 32-bit vectors, QF_BV) and a
   solver is asked for an input on which they differ. No such input
   (unsat) proves this particular change. An input found (sat) is a
   counterexample, which is reported.

   Semantics are those of the back ends: one storage slot per symbol,
   32-bit two's complement arithmetic, arithmetic shift right, shift
   amounts taken modulo 32. Division by zero and INT_MIN / -1 trap.
   SSA versions and phi nodes are ignored, they only annotate stores.

   Code which is not modeled (calls, pointers, arrays, floats) makes
   the proof SMT_UNSUPPORTED, never SMT_PROVED.

   Three proof shapes cover the optimizations:

   - smt_verify_region_equiv()  a piece of loop free code replaced
                                with another (fold, arith, motion);
   - smt_verify_fn_equiv()      a whole loop free function before and
                                after a pass;
   - smt_verify_loop()          a loop replaced with code computing
                                its result (closed form, unrolling).

   Verification is enabled by smt_verify_enable(), or by environment:

       FCC_VERIFY=1        verify, report to stderr;
       FCC_VERIFY=strict   also abort on a counterexample;
       FCC_SMT_SOLVER      solver command, "z3 -T:10" by default. The
                           query file name is appended;
       FCC_SMT_DIR         directory to keep the queries in. */

enum smt_result {
    /** No input on which the code differs. */
    SMT_PROVED,
    /** Counterexample found. */
    SMT_REFUTED,
    /** Solver gave up (timeout). */
    SMT_UNKNOWN,
    /** Code which is not modeled. */
    SMT_UNSUPPORTED,
    /** Solver could not be run. */
    SMT_NO_SOLVER
};

struct smt_stats {
    uint64_t proved;
    uint64_t refuted;
    uint64_t unknown;
    uint64_t unsupported;
    uint64_t no_solver;
};

struct ir_fn_decl;
struct ir_node;

/** Is verification on? Reads the environment on the first call. */
bool smt_verify_enabled(void);
void smt_verify_enable(bool on);
/** Abort on a counterexample. */
void smt_verify_strict(bool on);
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

/** Region [from, to): code from `from`, following branches, until
    `to` is reached. Every path must reach `to`. */
struct smt_region {
    struct ir_node *from;
    struct ir_node *to;
};

/** Region `a` replaced with region `b`. Symbols `observed` must hold
    the same values at the end of both, given the same values at the
    beginning, unless `a` traps. */
struct smt_region_spec {
    const char       *name;
    struct smt_region a;
    struct smt_region b;
    const uint64_t   *observed;
    uint64_t          observed_count;
};

enum smt_result smt_verify_region_equiv(const struct smt_region_spec *spec);

/** Loop free functions with the same arguments return the same value,
    unless `before` traps. */
enum smt_result smt_verify_fn_equiv(const char *name, struct ir_fn_decl *before, struct ir_fn_decl *after);

/** A loop

           header code, branches to `body` or to `exit`
       body:
           body code, falls to `latch`
       latch:
           jmp header
       exit:

    replaced with `repl`, which is executed in place of `body`, when the
    loop is entered (the header is kept). It computes the values of the
    `observed` symbols after the last iteration.

    The proof is by induction on the number of iterations `j`, the
    invariant being given by `summary`: the same computation as `repl`,
    but for `j` iterations instead of all of them, `j` being the value
    of the symbol `summary_count`. Stores to `summary_count` in `summary`
    are ignored. Then, if the loop is entered, M being the number of
    iterations computed by `repl`:

       base   the observed values satisfy the invariant for j = 0;
       trip   for j <= M, the header enters the body iff j < M;
       step   one more iteration keeps the invariant, and does not trap;
       exit   at j = M, the invariant gives the values `repl` computes;
       safe   `repl` does not trap.

    `pre` are facts about the values on entry to the header, which the
    transformation relies on (the counter starts at a known value).

    The invariant need not be correct for the proof to be sound, `repl`
    and the loop are what is compared. */
/** Symbol `sym` holds `value`. */
struct smt_fact {
    uint64_t sym;
    uint32_t value;
};

struct smt_loop_spec {
    const char       *name;
    struct ir_node   *header;
    struct ir_node   *body;
    struct ir_node   *latch;
    struct ir_node   *exit;
    struct smt_region summary;
    uint64_t          summary_count;
    struct smt_region repl;
    /* Number of iterations: immediate, or value of `trip_sym` after
       `repl`. */
    bool              trip_imm;
    uint32_t          trip;
    uint64_t          trip_sym;
    const uint64_t   *observed;
    uint64_t          observed_count;
    const struct smt_fact *pre;
    uint64_t          pre_count;
    /* If > 1, the step is proved for each residue of j modulo `split`
       on its own. The solver handles periodic code much better then. */
    uint32_t          split;
};

enum smt_result smt_verify_loop(const struct smt_loop_spec *spec);

#endif // WEAK_COMPILER_MIDDLE_END_VERIFY_SMT_H
