/* native.h - Interface between the code generator and a target ISA.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_NATIVE_H
#define WEAK_COMPILER_BACKEND_NATIVE_H

#if defined(CONFIG_USE_BACKEND_RISC_V)
# include "back_end/risc_v.h"
#else
# error "No target ISA selected"
#endif

#endif // WEAK_COMPILER_BACKEND_NATIVE_H
