/* dom.h - Related to dominator tree routines.
 * Copyright (C) 2024 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_MIDDLE_END_DOM_H
#define WEAK_COMPILER_MIDDLE_END_DOM_H

#include <stdint.h>
#include <stdbool.h>

struct ir_node;
struct ir_fn_decl;

void ir_dominator_tree(struct ir_fn_decl *decl);

void ir_dominance_frontier(struct ir_fn_decl *decl);

/** Judge of \p node is dominated by \p dom. */
bool ir_dominated_by(struct ir_node *node, struct ir_node *dom);

/** Judge if \p dom is dominator of \p node.

    Query is O(1): dominator tree is numbered by preorder walk over
    `idom_back`, and `dom` dominates `node` if interval of `node` is
    inside of interval of `dom`. Numbering is done on first query
    after the tree is changed. */
bool ir_dominates(struct ir_node *dom, struct ir_node *node);

/** Dominator tree of some function was changed: `idom` or `idom_back`
    of a node. Intervals of ir_dominates() are computed again. */
void ir_dominator_tree_changed();

#endif // WEAK_COMPILER_MIDDLE_END_DOM_H