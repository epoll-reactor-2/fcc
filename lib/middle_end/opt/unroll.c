/* unroll.c - Full unrolling of scalar loops.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

/* A scalar loop is a counted loop whose body only computes integer
   variables, without branches, calls or memory accesses (see scev.c).

   If the number of iterations M of such loop is a constant and the
   unrolled body would have at most UNROLL_MAX_STMTS statements, the
   loop is replaced with M copies of its body:

       for (int i = 0; i < 3; ++i)          r = r * 3 + i;
           r = r * 3 + i;                   i = i + 1;
                                            r = r * 3 + i;
                                            ...

   Constant folding and data flow optimization then turn the result
   into few statements, often into a single constant. Loops which have
   a closed form are better handled by the closed form pass, which
   does not depend on M (see ir_opt_loops()).

   \pre Computed CFG, dominator tree and SSA form (ir_ssa_build()).
        Without them nothing is done. */

#include "middle_end/opt/opt.h"
#include "middle_end/ir/ir.h"
#include "middle_end/ir/ir_ops.h"
#include "middle_end/ir/ssa.h"
#include "middle_end/opt/loop_emit.h"
#include "middle_end/opt/scev.h"
#include "util/vector.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

/** Maximum number of statements a loop may produce when unrolled. */
#define UNROLL_MAX_STMTS 16384

static struct ir_node *unroll_copy_expr(struct ir_node *ir)
{
    switch (ir->type) {
    case IR_IMM: {
        struct ir_imm *imm = ir->ir;
        return loop_int_imm((uint32_t) imm->imm.__int);
    }
    case IR_SYM:
        return loop_int_sym(((struct ir_sym *) ir->ir)->idx);
    case IR_BIN: {
        struct ir_bin *bin = ir->ir;
        return ir_bin_init(bin->op, unroll_copy_expr(bin->lhs), unroll_copy_expr(bin->rhs));
    }
    default:
        assert(0 && "Unexpected expression in a scalar loop");
        return NULL;
    }
}

static void unroll(struct ir_fn_decl *decl, struct scev_loop *l)
{
    ir_vector_t region = {0};
    /* The loop is gone, what is left of it belongs to the block the
       loop was in. */
    uint64_t    depth  = meta_block_depth_outer(l->latch->meta.block_depth);

    for (struct ir_node *it = l->header; it != l->latch->next; it = it->next) {
        vector_push_back(region, it);
    }

    /* Copies replace the whole loop, the condition included. */
    for (int64_t k = 0; k < l->count; ++k) {
        for (struct ir_node *it = l->body; it != l->latch; it = it->next) {
            if (it->type != IR_STORE) {
                continue;
            }

            struct ir_store *store = it->ir;
            struct ir_node  *copy  = ir_store_init(
                loop_int_sym(((struct ir_sym *) store->idx->ir)->idx),
                unroll_copy_expr(store->body)
            );

            memcpy(&copy->meta, &it->meta, sizeof (copy->meta));
            copy->meta.block_depth = depth;

            loop_insert_before(decl, l->after, copy);
        }
    }

    /* Declarations stay, phi nodes are dropped by SSA rebuild. */
    vector_foreach(region, k) {
        struct ir_node *it = vector_at(region, k);

        if (it->type != IR_ALLOCA && it->type != IR_PHI) {
            ir_stmt_remove(decl, it);
        } else {
            it->meta.block_depth = depth;
        }
    }

    vector_free(region);
}

static bool unroll_try(struct ir_fn_decl *decl, struct ir_node *latch)
{
    struct scev_loop l   = {0};
    uint64_t         cmp = 0;
    bool             ok  = 0;

    if (!scev_loop_analyze(decl, latch, &l)) {
        return 0;
    }

    ok = l.straight &&
         l.count_known &&
         l.count * (int64_t) l.body_stmts <= UNROLL_MAX_STMTS &&
         /* The condition temporary is not computed by the copies. */
         !(scev_loop_cmp_sym(&l, &cmp) && scev_used_outside(decl, &l, cmp));

    if (ok) {
        unroll(decl, &l);
    }

    scev_loop_free(&l);
    return ok;
}

bool ir_opt_unroll_fn_decl(struct ir_fn_decl *decl)
{
    if (!ir_ssa_computed(decl)) {
        return 0;
    }

    scev_fn_begin(decl);

    /* One loop at a time: CFG and dominators are stale afterwards. */
    for (struct ir_node *it = decl->body; it; it = it->next) {
        if (it->type == IR_JUMP && unroll_try(decl, it)) {
            return 1;
        }
    }

    return 0;
}

void ir_opt_unroll(struct ir_unit *ir)
{
    /* Innermost loops first: an outer loop is not scalar while it
       contains another one. */
    for (int round = 0; round < 64; ++round) {
        bool changed = 0;

        for (struct ir_node *it = ir->fn_decls; it; it = it->next) {
            bool was_optimized = ir_opt_unroll_fn_decl(it->ir);
            changed |= was_optimized;
            if (was_optimized) {
                ir_ssa_rebuild_fn(it->ir);
            }
        }

        if (!changed) {
            break;
        }
    }

    scev_cleanup();
}
