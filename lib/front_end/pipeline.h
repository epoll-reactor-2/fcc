/* pipeline.h - Whole frontend pipeline.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_FRONTEND_PIPELINE_H
#define WEAK_COMPILER_FRONTEND_PIPELINE_H

#include "util/compiler.h"

struct ast_node;

/** Generate AST with applied front-end semantic analysis
    and AST lowering. */
wur struct ast_node *front_end_pipeline(const char *filename);

#endif // WEAK_COMPILER_FRONTEND_PIPELINE_H
