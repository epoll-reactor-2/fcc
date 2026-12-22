/* opt_pipeline.c - Optimization pipeline.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* Optimizations feed each other:

     - fold turns operands into immediates, which lets arith apply
       its identities and makes conditions constant;
     - arith turns expressions into copies and immediates, which fold
       propagates further;
     - data flow removes the code made unreachable by folded
       conditions and the definitions nobody reads any more, and
       forwards temporaries, which gives fold and arith whole
       expressions to work on;
     - motion moves invariant code out of loops, after which fold
       sees definitions which dominate the whole loop, and data flow
       sees temporaries next to their uses;
     - loop passes replace scalar loops with closed form sums or with
       copies of their body, which fold turns into constants when
       the inputs are known, and which may turn an enclosing loop
       into a scalar one. Loops whose inputs are all constants are
       computed at compile time, their results are constants fold
       propagates further, maybe into the bounds of the next loop.

   Therefore the passes are repeated until the IR stops changing.
   Each pass leaves CFG, dominator tree and SSA form valid, so every
   pass works on precise information, no matter what was done
   before.

   Measured on random programs with the x86_64 back end (executed
   instructions, geometric mean against the unoptimized program):

       each pass once                          55%
       repeated until nothing changes          45%

   Most of the gain comes in the first three rounds, nothing changes
   after the sixth one. The order of the passes inside a round makes
   almost no difference once they are repeated.

   The order around the loop does matter:

     - declarations go first, so that motion does not have to move
       them, and they do not end up between hoisted definitions;
     - SSA form is left at the end. Phi nodes mean nothing to back
       ends, but they do affect register allocation, which produced
       up to 20% slower loops when left in place. */

#include "middle_end/opt/opt.h"
#include "middle_end/opt/local_array.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_dump.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/opt/scev.h"
#include "util/crc32.h"
#include <stdio.h>
#include <stdlib.h>

/* Each round strictly shrinks or simplifies the IR in practice; the
   limit only guards against two passes undoing each other forever. */
#define MAX_ROUNDS 16

static uint32_t fingerprint(struct ir_unit *ir)
{
    char    *buf  = NULL;
    size_t   size = 0;
    FILE    *mem  = open_memstream(&buf, &size);
    uint32_t crc  = 0;

    ir_dump_unit(mem, ir);
    fclose(mem);

    crc = crc32_string(buf);
    free(buf);

    return crc;
}

void ir_opt_loops(struct ir_unit *ir)
{
    /* Each step transforms one loop per function, CFG and SSA form
       are rebuilt after it. Closed form goes first: it does not grow
       with the number of iterations. */
    for (int round = 0; round < 64; ++round) {
        bool changed = 0;

        for (struct ir_node *it = ir->fn_decls; it; it = it->next) {
            struct ir_fn_decl *decl = it->ir;

            changed |= ir_opt_closed_form_fn_decl(decl) ||
                       ir_opt_unroll_fn_decl(decl);
        }

        if (!changed) {
            break;
        }

        ir_ssa_rebuild(ir);
    }

    scev_cleanup();
    local_arrays_cleanup();
}

static bool ir_opt_type_supported(struct ir_node *it)
{
    for (; it; it = it->next) {
        enum data_type dt = D_T_UNKNOWN;

        if (it->type == IR_ALLOCA)
            dt = ((struct ir_alloca *) it->ir)->dt;
        if (it->type == IR_ALLOCA_ARRAY)
            dt = ((struct ir_alloca_array *) it->ir)->dt;

        if (data_type_is_extended(dt))
            return 0;

        /* Objects with static storage are not optimized yet. */
        if (it->type == IR_STORE && ((struct ir_store *) it->ir)->body->type == IR_ADDR)
            return 0;
    }
    return 1;
}

/* Loop, which starts at the first statement of function, has
   no entry edge to its header, so SSA form misses phi nodes for
   variables defined before the loop, like arguments. */
static bool ir_opt_entry_is_target(struct ir_fn_decl *decl)
{
    if (!decl->body)
        return 0;

    uint64_t entry = decl->body->instr_idx;

    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_JUMP && ((struct ir_jump *) it->ir)->idx == entry)
            return 1;
        if (it->type == IR_COND && ((struct ir_cond *) it->ir)->goto_label == entry)
            return 1;
    }
    return 0;
}

/* Optimizations compute values as `char` and `int` do, so
   functions, which use other integer types (`long`, `unsigned`,
   ...) or objects with static storage, are not optimized yet. */
unused static bool ir_opt_supported(struct ir_fn_decl *decl)
{
    return ir_opt_type_supported(decl->args) && ir_opt_type_supported(decl->body) &&
           !ir_opt_entry_is_target(decl);
}

static void ir_opt_unit(struct ir_unit *ir);

void ir_opt(struct ir_unit *ir)
{
    vector_t(struct ir_node *) all = {0};
    struct ir_unit             opt = { .fn_protos = ir->fn_protos };
    struct ir_node            *last = NULL;

    for (struct ir_node *it = ir->fn_decls; it; it = it->next)
        vector_push_back(all, it);

    /* Unit of supported functions only. */
    vector_foreach(all, i) {
        struct ir_node *fn = vector_at(all, i);
        /* if (!ir_opt_supported(fn->ir))
               continue; */
        if (last)
            last->next = fn;
        else
            opt.fn_decls = fn;
        last = fn;
    }
    if (last)
        last->next = NULL;

    if (opt.fn_decls)
        ir_opt_unit(&opt);

    /* Original order of functions. */
    vector_foreach(all, i)
        vector_at(all, i)->next = i + 1 < all.count ? vector_at(all, i + 1) : NULL;

    vector_free(all);
}

static void ir_opt_unit(struct ir_unit *ir)
{
    uint32_t prev = 0;

    /* Declarations first: motion can then hoist definitions without
       moving their declarations, and nothing else cares about their
       position. */
    ir_opt_reorder(ir);
    ir_ssa_rebuild(ir);

    for (int round = 0; round < MAX_ROUNDS; ++round) {
        uint32_t curr = 0;

        puts("ir_opt_coalesce");
        ir_opt_coalesce(ir);
        ir_opt_fold(ir);
        ir_opt_arith(ir);
        ir_opt_data_flow(ir);
        ir_opt_motion(ir);
        ir_opt_loops(ir);

        curr = fingerprint(ir);
        if (round > 0 && curr == prev) {
            break;
        }
        prev = curr;
    }

    ir_ssa_destroy(ir);
}
