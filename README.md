# Flappy C Compiler

C11 compiler with RISC-V/x86-64 backends and middle-end optimizations.

## Maturity

Tested against following projects: SQLite3, U-Boot, Mesa, nginx, RVVM. Linux Kernel compilation
is on the way.

## Features

### Optimizations are on the board

- Constant propagation
- Loop unrolling
- Closed-form folding (linear sums with/without condition, polynomials)
- Z3-based verification of optimization correctness

Example:

```c
#define ARRAY_SIZE(x) (sizeof (x) / sizeof (*x))

int main() {
    int mem[5] = {0};
    for (int i = 0; i < ARRAY_SIZE(mem); ++i) {
       mem[i] = ARRAY_SIZE(mem) - i;
    }
    int sum = 0;
    for (int i = 0; i < ARRAY_SIZE(mem); ++i) {
        if (mem[i] % 2 == 0) {
            sum += mem[i];
        }
    }
    return sum;
}
```

IR:

```
Optimized IR:
global __fcc_va_regs[0] extern
global __fcc_va_stack[0] extern
global __fcc_ret_addr[0] extern
fun main():
       0:   ret 6
```

Assembly:

```asm
0000000000001130 <main>:
    1130: b8 06 00 00 00        mov    $0x6,%eax
    1135: c3                    ret
```
