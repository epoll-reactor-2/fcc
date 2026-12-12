/* tools.h - ISA-specific tools to inspect and execute.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_BACKEND_TOOLS_H
#define WEAK_COMPILER_BACKEND_TOOLS_H

#if defined CONFIG_USE_BACKEND_RISC_V
#define __back_end_tool_readelf "riscv64-linux-gnu-readelf"
#define __back_end_tool_objdump "riscv64-linux-gnu-objdump"
#define __back_end_tool_exec    "qemu-riscv64-static"
#elif defined CONFIG_USE_BACKEND_X86_64
#define __back_end_tool_readelf "readelf"
#define __back_end_tool_objdump "objdump"
#define __back_end_tool_exec    "env"
#endif /* CONFIG_USE_BACKEND_* */

#endif /* WEAK_COMPILER_BACKEND_TOOLS_H */
