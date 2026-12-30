/* prelude.h - Builtins of GCC, which fcc implements in C.
 * Copyright (C) 2026 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef FCC_PRELUDE_H
#define FCC_PRELUDE_H

typedef struct __fcc_va_list_tag {
    unsigned int  gp_offset;
    unsigned int  fp_offset;
    void         *overflow_arg_area;
    void         *reg_save_area;
} __fcc_va_list[1];

/* 6 integer argument registers, then 8 floating point ones. */
extern char __fcc_va_regs[176];
extern char __fcc_va_stack[8];

/* Return address of current function. Addresses of outer ones are
   not known without frame pointers, they are 0, as GCC allows. */
extern char __fcc_ret_addr[8];
#define __builtin_return_address(level) ((level) == 0 ? *(void **) __fcc_ret_addr : (void *) 0)
#define __builtin_extract_return_addr(addr) (addr)
#define __builtin_frob_return_addr(addr)    (addr)

/* Hints. Instruction cache of x86-64 is coherent. */
#define __builtin_prefetch(addr, ...)       ((void) (addr))
#define __builtin___clear_cache(from, to)   ((void) (from), (void) (to))

static inline void __fcc_va_start(struct __fcc_va_list_tag *ap, unsigned int gp,
                                  unsigned int fp, void *regs, void *stack)
{
    ap->gp_offset = gp;
    ap->fp_offset = fp;
    ap->overflow_arg_area = stack;
    ap->reg_save_area = regs;
}

static inline void *__fcc_va_arg(struct __fcc_va_list_tag *ap)
{
    char *p = 0;
    if (ap->gp_offset < 48) {
        p = (char *) ap->reg_save_area + ap->gp_offset;
        ap->gp_offset = ap->gp_offset + 8;
    } else {
        p = (char *) ap->overflow_arg_area;
        ap->overflow_arg_area = p + 8;
    }
    return p;
}

/* Address of `double` argument. */
static inline void *__fcc_va_arg_fp(struct __fcc_va_list_tag *ap)
{
#if defined(__riscv)
    /* Variable floating point arguments are in integer registers. */
    return __fcc_va_arg(ap);
#else
    char *p = 0;
    if (ap->fp_offset < 176) {
        p = (char *) ap->reg_save_area + ap->fp_offset;
        ap->fp_offset = ap->fp_offset + 16;
    } else {
        p = (char *) ap->overflow_arg_area;
        ap->overflow_arg_area = p + 8;
    }
    return p;
#endif
}

static inline void __fcc_va_copy(struct __fcc_va_list_tag *dst,
                                 struct __fcc_va_list_tag *src)
{
    *dst = *src;
}

/* Preprocessor directives used by popular compilers (GCC/Clang) for
   defining alternative linking symbols. Since we don't want to
    */
#define __ASMNAME(cname)                     __ASMNAME2(__USER_LABEL_PREFIX__, cname)
#define __ASMNAME2(prefix, cname)            __STRING(prefix) cname
#define __REDIRECT(name, proto, alias)       name proto __asm__(__ASMNAME(#alias))
#define __REDIRECT_NTH(name, proto, alias)   name proto __asm__(__ASMNAME(#alias))
#define __REDIRECT_NTHNL(name, proto, alias) name proto __asm__(__ASMNAME(#alias))

void *malloc(unsigned long);

static inline void *__fcc_alloca(unsigned long n)
{
    return malloc(n);
}

void free(void *);

/* Variable length arrays. */
static inline void *__fcc_vla_alloc(unsigned long n)
{
    return malloc(n ? n : 1);
}

static inline void __fcc_vla_free(void *array)
{
    free(*(void **) array);
}

static inline int __builtin_ctz(unsigned int x)
{
    int n = 0;
    while (n < 32 && !(x & 1)) {
        x = x >> 1;
        ++n;
    }
    return n;
}

static inline int __builtin_ctzl(unsigned long x)
{
    int n = 0;
    while (n < 64 && !(x & 1)) {
        x = x >> 1;
        ++n;
    }
    return n;
}

static inline int __builtin_clz(unsigned int x)
{
    int n = 0;
    while (n < 32 && !(x & 0x80000000U)) {
        x = x << 1;
        ++n;
    }
    return n;
}

/* GCC >= 7 has _FloatN types built in, glibc headers use them
   in prototypes. There is no binary128 support, so _Float128
   is just named. */
typedef float               _Float32;
typedef double              _Float64;
typedef double              _Float32x;
typedef long double         _Float64x;
typedef long double         _Float128;
typedef unsigned long long  __uint128_t __attribute__((vector_size(16)));
typedef long long           __int128_t  __attribute__((vector_size(16)));

static inline unsigned short __builtin_bswap16(unsigned short x)
{
    return (unsigned short) ((x >> 8) | (x << 8));
}

static inline unsigned int __builtin_bswap32(unsigned int x)
{
    return (x >> 24) | ((x >> 8) & 0xFF00U) | ((x << 8) & 0xFF0000U) | (x << 24);
}

static inline unsigned long __builtin_bswap64(unsigned long x)
{
    return ((unsigned long)__builtin_bswap32((unsigned int) x) << 32) |
                           __builtin_bswap32((unsigned int)(x  >> 32));
}

/* Type generic classification builtins of GCC <math.h>. Value
   is converted to double, its IEEE 754 bits are examined. */
static inline int __fcc_dclass(double x)
{
    /* 0 zero, 1 subnormal, 2 normal, 3 infinity, 4 NaN. Layout
       of double is binary32 or binary64. */
    unsigned long e = 0;
    unsigned long m = 0;
    if (sizeof(double) == 4) {
        unsigned int b = *(unsigned int *) &x;
        e = (b >> 23) & 0xFF;
        m = b & 0x7FFFFF;
        if (e == 0xFF) {
            return m ? 4 : 3;
        }
    } else {
        unsigned long b = *(unsigned long *) &x;
        e = (b >> 52) & 0x7FF;
        m = b & 0xFFFFFFFFFFFFFUL;
        if (e == 0x7FF) {
            return m ? 4 : 3;
        }
    }
    if (e == 0) {
        return m ? 1 : 0;
    }
    return 2;
}

static inline int __fcc_signbit(double x)
{
    if (sizeof(double) == 4) {
        return (int) (*(unsigned int *) &x >> 31);
    }
    return (int) (*(unsigned long *) &x >> 63);
}

static inline double __fcc_special(int nan)
{
    unsigned long b = 0;
    if (sizeof(double) == 4) {
        unsigned int f = nan ? 0x7FC00000U : 0x7F800000U;
        return *(double *) &f;
    }
    b = nan ? 0x7FF8000000000000UL : 0x7FF0000000000000UL;
    return *(double *) &b;
}

static inline int __fcc_isnan(double x)
{
    return __fcc_dclass(x) == 4;
}

static inline int __fcc_isinf_sign(double x)
{
    if (__fcc_dclass(x) != 3) {
          return 0;
    }
    return __fcc_signbit(x) ? -1 : 1;
}

static inline int __fcc_fpclassify(int nan, int inf, int norm, int sub, int zero, double x)
{
    int c = __fcc_dclass(x);
    return c == 4 ? nan : c == 3 ? inf : c == 2 ? norm : c == 1 ? sub : zero;
}

#define __builtin_isnan(x)                  __fcc_isnan((double) (x))
#define __builtin_isinf_sign(x)             __fcc_isinf_sign((double) (x))
#define __builtin_isinf(x)                 (__fcc_isinf_sign((double) (x)) != 0)
#define __builtin_isfinite(x)              (__fcc_dclass((double) (x)) < 3)
#define __builtin_isnormal(x)              (__fcc_dclass((double) (x)) == 2)
#define __builtin_signbit(x)                __fcc_signbit((double) (x))
#define __builtin_signbitf(x)               __builtin_signbit(x)
#define __builtin_signbitl(x)               __builtin_signbit(x)
#define __builtin_fpclassify(nan, inf, norm, sub, zero, x)                     \
                                            __fcc_fpclassify(nan, inf, norm, sub, zero, (double) (x))
#define __builtin_isgreater(x, y)           ((x) > (y))
#define __builtin_isgreaterequal(x, y)      ((x) >= (y))
#define __builtin_isless(x, y)              ((x) < (y))
#define __builtin_islessequal(x, y)         ((x) <= (y))
#define __builtin_islessgreater(x, y)       ((x) < (y) || (x) > (y))
#define __builtin_isunordered(x, y)        (__fcc_isnan((double)(x)) || __fcc_isnan((double) (y)))
#define __builtin_huge_val()                __fcc_special(0)
#define __builtin_huge_valf()              ((float) __builtin_huge_val())
#define __builtin_huge_vall()              ((long double) __builtin_huge_val())
#define __builtin_inf()                     __builtin_huge_val()
#define __builtin_inff()                    __builtin_huge_valf()
#define __builtin_infl()                    __builtin_huge_vall()
#define __builtin_nan(s)                    __fcc_special(1)
#define __builtin_nanf(s)                  ((float) __builtin_nan(s))
#define __builtin_nanl(s)                  ((long double) __builtin_nan(s))

/* __atomic and __sync builtins. Operations are functions of
   libatomic for size of object, value is converted back to
   type of object. */
unsigned char __atomic_load_1(const volatile void *,  int);
unsigned short __atomic_load_2(const volatile void *, int);
unsigned int __atomic_load_4(const volatile void *,   int);
unsigned long __atomic_load_8(const volatile void *,  int);

void __atomic_store_1(volatile void *, unsigned char,  int);
void __atomic_store_2(volatile void *, unsigned short, int);
void __atomic_store_4(volatile void *, unsigned int,   int);
void __atomic_store_8(volatile void *, unsigned long,  int);

_Bool __atomic_compare_exchange_1(volatile void *, void *, unsigned char,  _Bool, int, int);
_Bool __atomic_compare_exchange_2(volatile void *, void *, unsigned short, _Bool, int, int);
_Bool __atomic_compare_exchange_4(volatile void *, void *, unsigned int,   _Bool, int, int);
_Bool __atomic_compare_exchange_8(volatile void *, void *, unsigned long,  _Bool, int, int);

#define __FCC_ATOMIC_RMW(op)                                                    \
    unsigned char  op##_1(volatile void *, unsigned char,  int);                \
    unsigned short op##_2(volatile void *, unsigned short, int);                \
    unsigned int   op##_4(volatile void *, unsigned int,   int);                \
    unsigned long  op##_8(volatile void *, unsigned long,  int);

__FCC_ATOMIC_RMW(__atomic_exchange)
__FCC_ATOMIC_RMW(__atomic_fetch_add)
__FCC_ATOMIC_RMW(__atomic_fetch_sub)
__FCC_ATOMIC_RMW(__atomic_fetch_and)
__FCC_ATOMIC_RMW(__atomic_fetch_or)
__FCC_ATOMIC_RMW(__atomic_fetch_xor)
__FCC_ATOMIC_RMW(__atomic_fetch_nand)
__FCC_ATOMIC_RMW(__atomic_add_fetch)
__FCC_ATOMIC_RMW(__atomic_sub_fetch)
__FCC_ATOMIC_RMW(__atomic_and_fetch)
__FCC_ATOMIC_RMW(__atomic_or_fetch)
__FCC_ATOMIC_RMW(__atomic_xor_fetch)
__FCC_ATOMIC_RMW(__atomic_nand_fetch)
#undef __FCC_ATOMIC_RMW

void atomic_thread_fence(int);
void atomic_signal_fence(int);

#define __fcc_atomic_call(p, f, ...)                                            \
    (sizeof(*(p)) == 8 ? (unsigned long) f##_8((p), __VA_ARGS__)                \
   : sizeof(*(p)) == 4 ? (unsigned long) f##_4((p), __VA_ARGS__)                \
   : sizeof(*(p)) == 2 ? (unsigned long) f##_2((p), __VA_ARGS__)                \
                       : (unsigned long) f##_1((p), __VA_ARGS__))

#define __fcc_atomic_value(p, f, ...)   ((__typeof__(*(p))) __fcc_atomic_call(p, f, __VA_ARGS__))
#define __atomic_load_n(p, o)           __fcc_atomic_value(p, __atomic_load, (o))
#define __atomic_store_n(p, v, o)       ((void) __fcc_atomic_call(p, __atomic_store_v, (unsigned long) (v), (o)))

static inline unsigned long __atomic_store_v_1(volatile void *p, unsigned long v, int o)
{
    __atomic_store_1(p, v, o);
    return 0;
}

static inline unsigned long __atomic_store_v_2(volatile void *p, unsigned long v, int o)
{
    __atomic_store_2(p, v, o);
    return 0;
}

static inline unsigned long __atomic_store_v_4(volatile void *p, unsigned long v, int o)
{
    __atomic_store_4(p, v, o);
    return 0;
}

static inline unsigned long __atomic_store_v_8(volatile void *p, unsigned long v, int o)
{
    __atomic_store_8(p, v, o);
    return 0;
}

#define __atomic_exchange_n(p, v, o)                    __fcc_atomic_value(p, __atomic_exchange, (unsigned long)(v), (o))
#define __atomic_compare_exchange_n(p, e, d, w, s, f)   ((_Bool) __fcc_atomic_call(p, __atomic_compare_exchange, (e), (unsigned long) (d), (s), (f), (w)))

#define __atomic_load(p, r, o)                          ((void) (*(r) = __atomic_load_n(p, o)))
#define __atomic_store(p, v, o)                         __atomic_store_n(p, *(v), o)
#define __atomic_exchange(p, v, r, o)                   ((void) (*(r) = __atomic_exchange_n(p, *(v), o)))
#define __atomic_compare_exchange(p, e, d, w, s, f)     __atomic_compare_exchange_n(p, e, *(d), w, s, f)
#define __atomic_fetch_add(p, v, o)                     __fcc_atomic_value(p, __atomic_fetch_add, (unsigned long)(v), (o))
#define __atomic_fetch_sub(p, v, o)                     __fcc_atomic_value(p, __atomic_fetch_sub, (unsigned long)(v), (o))
#define __atomic_fetch_and(p, v, o)                     __fcc_atomic_value(p, __atomic_fetch_and, (unsigned long)(v), (o))
#define __atomic_fetch_or(p, v, o)                      __fcc_atomic_value(p, __atomic_fetch_or, (unsigned long)(v), (o))
#define __atomic_fetch_xor(p, v, o)                     __fcc_atomic_value(p, __atomic_fetch_xor, (unsigned long)(v), (o))
#define __atomic_fetch_nand(p, v, o)                    __fcc_atomic_value(p, __atomic_fetch_nand, (unsigned long)(v), (o))
#define __atomic_add_fetch(p, v, o)                     __fcc_atomic_value(p, __atomic_add_fetch, (unsigned long)(v), (o))
#define __atomic_sub_fetch(p, v, o)                     __fcc_atomic_value(p, __atomic_sub_fetch, (unsigned long)(v), (o))
#define __atomic_and_fetch(p, v, o)                     __fcc_atomic_value(p, __atomic_and_fetch, (unsigned long)(v), (o))
#define __atomic_or_fetch(p, v, o)                      __fcc_atomic_value(p, __atomic_or_fetch, (unsigned long)(v), (o))
#define __atomic_xor_fetch(p, v, o)                     __fcc_atomic_value(p, __atomic_xor_fetch, (unsigned long)(v), (o))
#define __atomic_nand_fetch(p, v, o)                    __fcc_atomic_value(p, __atomic_nand_fetch, (unsigned long)(v), (o))
#define __atomic_test_and_set(p, o)                     (__atomic_exchange_n((volatile unsigned char *)(p), 1, o) != 0)
#define __atomic_clear(p, o)                            __atomic_store_n((volatile unsigned char *)(p), 0, o)
#define __atomic_thread_fence(o)                        atomic_thread_fence(o)
#define __atomic_signal_fence(o)                        atomic_signal_fence(o)
#define __atomic_always_lock_free(n, p)                 ((n) <= 8)
#define __atomic_is_lock_free(n, p)                     ((n) <= 8)
#define __sync_fetch_and_add(p, v, ...)                 __atomic_fetch_add(p, v, 5)
#define __sync_fetch_and_sub(p, v, ...)                 __atomic_fetch_sub(p, v, 5)
#define __sync_fetch_and_or(p, v, ...)                  __atomic_fetch_or(p, v, 5)
#define __sync_fetch_and_and(p, v, ...)                 __atomic_fetch_and(p, v, 5)
#define __sync_fetch_and_xor(p, v, ...)                 __atomic_fetch_xor(p, v, 5)
#define __sync_fetch_and_nand(p, v, ...)                __atomic_fetch_nand(p, v, 5)
#define __sync_add_and_fetch(p, v, ...)                 __atomic_add_fetch(p, v, 5)
#define __sync_sub_and_fetch(p, v, ...)                 __atomic_sub_fetch(p, v, 5)
#define __sync_or_and_fetch(p, v, ...)                  __atomic_or_fetch(p, v, 5)
#define __sync_and_and_fetch(p, v, ...)                 __atomic_and_fetch(p, v, 5)
#define __sync_xor_and_fetch(p, v, ...)                 __atomic_xor_fetch(p, v, 5)
#define __sync_nand_and_fetch(p, v, ...)                __atomic_nand_fetch(p, v, 5)

#define __sync_bool_compare_and_swap(p, old, new, ...)                          \
    ({                                                                          \
        __typeof__(*(p)) __fcc_e = (old);                                       \
        __atomic_compare_exchange_n(p, &__fcc_e, new, 0, 5, 5);                 \
    })

#define __sync_val_compare_and_swap(p, old, new, ...)                           \
    ({                                                                          \
        __typeof__(*(p)) __fcc_e = (old);                                       \
        __atomic_compare_exchange_n(p, &__fcc_e, new, 0, 5, 5);                 \
        __fcc_e;                                                                \
    })

#define __sync_lock_test_and_set(p, v, ...) __atomic_exchange_n(p, v, 2)
#define __sync_lock_release(p, ...)         __atomic_store_n(p, 0, 3)
#define __sync_synchronize()                atomic_thread_fence(5)

/* Integer overflow builtins: result is exact, sign and
   magnitude are computed, then it is checked to fit type of
   `*r`, which gets truncated value. */
static inline int __fcc_overflow(int op, unsigned long am, int an,
                                 unsigned long bm, int bn, void *r,
                                 unsigned long size, int rsigned)
{
    int rn = 0;
    unsigned long rm = 0;
    int big = 0;
    if (op == 1) {
        bn = !bn && bm != 0;
    }
    if (op == 2) {
        unsigned long a0  = am & 0xFFFFFFFFUL;
        unsigned long a1  = am >> 32;
        unsigned long b0  = bm & 0xFFFFFFFFUL;
        unsigned long b1  = bm >> 32;
        unsigned long p01 = a0 * b1;
        unsigned long p10 = a1 * b0;
        unsigned long mid = ((a0 * b0) >> 32) + (p01 & 0xFFFFFFFFUL) + (p10 & 0xFFFFFFFFUL);
        big = a1 * b1 + (p01 >> 32) + (p10 >> 32) + (mid >> 32) != 0;
        rm = am * bm;
        rn = an != bn;
    } else if (an == bn) {
        rm = am + bm;
        big = rm < am;
        rn = an;
    } else if (am >= bm) {
        rm = am - bm;
        rn = an;
    } else {
        rm = bm - am;
        rn = bn;
    }
    if (rm == 0 && !big) {
        rn = 0;
    }
    unsigned long v = rn ? -rm : rm;
    unsigned long bits = size * 8;
    int ovf = big;
    if (!ovf && rsigned) {
        ovf = rn ? rm > (1UL << (bits - 1)) : rm >= (1UL << (bits - 1));
    }
    else if (!ovf) {
        ovf = rn || (bits < 64 && (rm >> bits) != 0);
    }
    if (size == 1) {
        *(unsigned char *) r = (unsigned char) v;
    } else if (size == 2) {
        *(unsigned short *) r = (unsigned short) v;
    } else if (size == 4) {
        *(unsigned int *) r = (unsigned int) v;
    } else {
        *(unsigned long *) r = v;
    }
    return ovf;
}

#define __fcc_is_neg(x)                 ((__typeof__(x)) -1 < 0 && (x) < 0)
#define __fcc_mag(x)                    (__fcc_is_neg(x) ? -(unsigned long) (x) : (unsigned long) (x))

#define __fcc_overflow_op(op, a, b, r)                                          \
    ({                                                                          \
        __typeof__(a) __fcc_a = (a);                                            \
        __typeof__(b) __fcc_b = (b);                                            \
        __fcc_overflow(op, __fcc_mag(__fcc_a), __fcc_is_neg(__fcc_a),           \
                       __fcc_mag(__fcc_b), __fcc_is_neg(__fcc_b), (r),          \
                       sizeof(*(r)), (__typeof__(*(r)))-1 < 0);                 \
    })

#define __builtin_add_overflow(a, b, r) __fcc_overflow_op(0, a, b, r)
#define __builtin_sub_overflow(a, b, r) __fcc_overflow_op(1, a, b, r)
#define __builtin_mul_overflow(a, b, r) __fcc_overflow_op(2, a, b, r)

static inline int __builtin_clzl(unsigned long x)
{
    int n = 0;
    while (n < 64 && !(x & 0x8000000000000000UL)) {
        x = x << 1;
        ++n;
    }
    return n;
}

#define __builtin_clzll(x) __builtin_clzl(x)
#define __builtin_ctzll(x) __builtin_ctzl(x)

static inline int __builtin_popcountl(unsigned long x)
{
    int n = 0;
    while (x) {
        n = n + (int)(x & 1);
        x = x >> 1;
    }
    return n;
}

#define __builtin_ffs(x)            ((x) ? __builtin_ctz(x) + 1 : 0)
#define __builtin_ffsl(x)           ((x) ? __builtin_ctzl(x) + 1 : 0)
#define __builtin_ffsll(x)          __builtin_ffsl(x)
#define __builtin_popcountll(x)     __builtin_popcountl(x)

/* Library builtins of GCC, like __builtin_memcpy, are calls of
   library functions. Prototypes have own names, so they do not
   conflict with declarations of headers. */
void *__fcc_lib_memcpy(void *, const void *, unsigned long) __asm__("memcpy");
#define __builtin_memcpy __fcc_lib_memcpy
void *__fcc_lib_memmove(void *, const void *, unsigned long) __asm__("memmove");
#define __builtin_memmove __fcc_lib_memmove
void *__fcc_lib_memset(void *, int, unsigned long) __asm__("memset");
#define __builtin_memset __fcc_lib_memset
int __fcc_lib_memcmp(const void *, const void *, unsigned long) __asm__("memcmp");
#define __builtin_memcmp __fcc_lib_memcmp
void *__fcc_lib_memchr(const void *, int, unsigned long) __asm__("memchr");
#define __builtin_memchr __fcc_lib_memchr
unsigned long __fcc_lib_strlen(const char *) __asm__("strlen");
#define __builtin_strlen __fcc_lib_strlen
int __fcc_lib_strcmp(const char *, const char *) __asm__("strcmp");
#define __builtin_strcmp __fcc_lib_strcmp
int __fcc_lib_strncmp(const char *, const char *, unsigned long) __asm__("strncmp");
#define __builtin_strncmp __fcc_lib_strncmp
char *__fcc_lib_strcpy(char *, const char *) __asm__("strcpy");
#define __builtin_strcpy __fcc_lib_strcpy
char *__fcc_lib_strncpy(char *, const char *, unsigned long) __asm__("strncpy");
#define __builtin_strncpy __fcc_lib_strncpy
char *__fcc_lib_strcat(char *, const char *) __asm__("strcat");
#define __builtin_strcat __fcc_lib_strcat
char *__fcc_lib_strchr(const char *, int) __asm__("strchr");
#define __builtin_strchr __fcc_lib_strchr
char *__fcc_lib_strrchr(const char *, int) __asm__("strrchr");
#define __builtin_strrchr __fcc_lib_strrchr
char *__fcc_lib_strstr(const char *, const char *) __asm__("strstr");
#define __builtin_strstr __fcc_lib_strstr
void *__fcc_lib_malloc(unsigned long) __asm__("malloc");
#define __builtin_malloc __fcc_lib_malloc
void *__fcc_lib_calloc(unsigned long, unsigned long) __asm__("calloc");
#define __builtin_calloc __fcc_lib_calloc
void *__fcc_lib_realloc(void *, unsigned long) __asm__("realloc");
#define __builtin_realloc __fcc_lib_realloc
void __fcc_lib_free(void *) __asm__("free");
#define __builtin_free __fcc_lib_free
void __fcc_lib_abort(void) __asm__("abort");
#define __builtin_abort __fcc_lib_abort
void __fcc_lib_exit(int) __asm__("exit");
#define __builtin_exit __fcc_lib_exit
int __fcc_lib_abs(int) __asm__("abs");
#define __builtin_abs __fcc_lib_abs
long __fcc_lib_labs(long) __asm__("labs");
#define __builtin_labs __fcc_lib_labs
long long __fcc_lib_llabs(long long) __asm__("llabs");
#define __builtin_llabs __fcc_lib_llabs
double __fcc_lib_fabs(double) __asm__("fabs");
#define __builtin_fabs __fcc_lib_fabs
float __fcc_lib_fabsf(float) __asm__("fabsf");
#define __builtin_fabsf __fcc_lib_fabsf
long double __fcc_lib_fabsl(long double) __asm__("fabsl");
#define __builtin_fabsl __fcc_lib_fabsl
double __fcc_lib_copysign(double, double) __asm__("copysign");
#define __builtin_copysign __fcc_lib_copysign
float __fcc_lib_copysignf(float, float) __asm__("copysignf");
#define __builtin_copysignf __fcc_lib_copysignf
long double __fcc_lib_copysignl(long double, long double) __asm__("copysignl");
#define __builtin_copysignl __fcc_lib_copysignl
double __fcc_lib_sqrt(double) __asm__("sqrt");
#define __builtin_sqrt __fcc_lib_sqrt
float __fcc_lib_sqrtf(float) __asm__("sqrtf");
#define __builtin_sqrtf __fcc_lib_sqrtf
double __fcc_lib_floor(double) __asm__("floor");
#define __builtin_floor __fcc_lib_floor
float __fcc_lib_floorf(float) __asm__("floorf");
#define __builtin_floorf __fcc_lib_floorf
double __fcc_lib_ceil(double) __asm__("ceil");
#define __builtin_ceil __fcc_lib_ceil
float __fcc_lib_ceilf(float) __asm__("ceilf");
#define __builtin_ceilf __fcc_lib_ceilf
double __fcc_lib_trunc(double) __asm__("trunc");
#define __builtin_trunc __fcc_lib_trunc
float __fcc_lib_truncf(float) __asm__("truncf");
#define __builtin_truncf __fcc_lib_truncf
double __fcc_lib_round(double) __asm__("round");
#define __builtin_round __fcc_lib_round
float __fcc_lib_roundf(float) __asm__("roundf");
#define __builtin_roundf __fcc_lib_roundf
double __fcc_lib_rint(double) __asm__("rint");
#define __builtin_rint __fcc_lib_rint
float __fcc_lib_rintf(float) __asm__("rintf");
#define __builtin_rintf __fcc_lib_rintf
double __fcc_lib_nearbyint(double) __asm__("nearbyint");
#define __builtin_nearbyint __fcc_lib_nearbyint
float __fcc_lib_nearbyintf(float) __asm__("nearbyintf");
#define __builtin_nearbyintf __fcc_lib_nearbyintf
double __fcc_lib_fmin(double, double) __asm__("fmin");
#define __builtin_fmin __fcc_lib_fmin
float __fcc_lib_fminf(float, float) __asm__("fminf");
#define __builtin_fminf __fcc_lib_fminf
double __fcc_lib_fmax(double, double) __asm__("fmax");
#define __builtin_fmax __fcc_lib_fmax
float __fcc_lib_fmaxf(float, float) __asm__("fmaxf");
#define __builtin_fmaxf __fcc_lib_fmaxf
double __fcc_lib_fma(double, double, double) __asm__("fma");
#define __builtin_fma __fcc_lib_fma
float __fcc_lib_fmaf(float, float, float) __asm__("fmaf");
#define __builtin_fmaf __fcc_lib_fmaf
double __fcc_lib_ldexp(double, int) __asm__("ldexp");
#define __builtin_ldexp __fcc_lib_ldexp
float __fcc_lib_ldexpf(float, int) __asm__("ldexpf");
#define __builtin_ldexpf __fcc_lib_ldexpf
double __fcc_lib_frexp(double, int *) __asm__("frexp");
#define __builtin_frexp __fcc_lib_frexp
float __fcc_lib_frexpf(float, int *) __asm__("frexpf");
#define __builtin_frexpf __fcc_lib_frexpf
int __fcc_lib_printf(const char *, ...) __asm__("printf");
#define __builtin_printf __fcc_lib_printf
int __fcc_lib_puts(const char *) __asm__("puts");
#define __builtin_puts __fcc_lib_puts
int __fcc_lib_putchar(int) __asm__("putchar");
#define __builtin_putchar __fcc_lib_putchar
#define __builtin_assume_aligned(p, ...) ((void *)(p))

static inline int __builtin_popcount(unsigned int x)
{
    int n = 0;
    while (x) {
        n = n + (int)(x & 1);
        x = x >> 1;
    }
    return n;
}

static inline void __builtin_ia32_pause(void)
{
    asm volatile ("pause" ::: "memory");
}

#endif /* FCC_PRELUDE_H */
