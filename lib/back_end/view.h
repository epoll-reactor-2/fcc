/* view.h - Godbolt-like compilation stages dump.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_VIEW_H
#define WEAK_COMPILER_BACKEND_VIEW_H

struct ir_unit;

/** Compile the unit and print source, IR and disassembly side
    by side. See back_end/tools.h to examine which objdump or
    executor do you need depending on the ISA. */
void back_end_view(struct ir_unit *unit, const char *source_path);

#endif // WEAK_COMPILER_BACKEND_VIEW_H
