/* native.h - Interface between the code generator and a target ISA.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_NATIVE_H
#define WEAK_COMPILER_BACKEND_NATIVE_H

#if defined(CONFIG_USE_BACKEND_RISC_V)
# include "back_end/isa/risc_v.h"
#elif defined(CONFIG_USE_BACKEND_X86_64)
# include "back_end/isa/x86_64.h"
#else
# error "No target ISA selected"
#endif

#endif // WEAK_COMPILER_BACKEND_NATIVE_H
