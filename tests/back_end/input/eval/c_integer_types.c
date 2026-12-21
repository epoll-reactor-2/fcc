//33554431
/* Integer types other than char and int: unsigned arithmetic,
   64-bit arithmetic, conversions and literal types. Each check
   sets its own bit of the result. */
unsigned int u_add(unsigned int a, unsigned int b) {
    return a + b;
}

long l_mul(long a, long b) {
    return a * b;
}

unsigned long ul_div(unsigned long a, unsigned long b) {
    return a / b;
}

short to_short(int x) {
    return x;
}

unsigned char to_uchar(int x) {
    return x;
}

int main() {
    int r = 0;
    unsigned int u = 0;
    int i = -1;
    long big = 3000000000L;
    unsigned long ul = 0;
    unsigned short us = 65535;
    signed char sc = -128;

    /* Unsigned wraparound and comparison. */
    u = u - 1;
    if (u == 4294967295u)                  r = r | 1;
    if (u > 0)                             r = r | 2;
    if (u_add(4294967295u, 2) == 1)        r = r | 4;
    /* Usual arithmetic conversions: -1 becomes unsigned. */
    if (!(i < 1u))                         r = r | 8;
    if (i < 1)                             r = r | 16;
    /* Unsigned division and shift. */
    if (u / 2 == 2147483647u)              r = r | 32;
    if (u % 10 == 5)                       r = r | 64;
    if ((u >> 31) == 1)                    r = r | 128;
    if ((i >> 31) == -1)                   r = r | 256;
    /* 64-bit arithmetic. */
    if (big * 2 == 6000000000L)            r = r | 512;
    if (l_mul(100000, 100000) == 10000000000L) r = r | 1024;
    if (sizeof(long) == 8 && sizeof(short) == 2) r = r | 2048;
    ul = ul - 1;
    if (ul_div(ul, 2) == 9223372036854775807UL) r = r | 4096;
    if ((ul >> 63) == 1)                   r = r | 8192;
    /* Literal types. */
    if (sizeof(4294967296) == 8)           r = r | 16384;
    if (sizeof(0xFFFFFFFF) == 4 && 0xFFFFFFFF > 0) r = r | 32768;
    /* Narrow types. */
    us = us + 1;
    if (us == 0)                           r = r | 65536;
    if (to_short(65537) == 1)              r = r | 131072;
    if (to_uchar(-1) == 255)               r = r | 262144;
    sc = sc - 1;
    if (sc == 127)                         r = r | 524288;
    /* Conversions. */
    if ((int) big == -1294967296)          r = r | 1048576;
    if ((unsigned long) i == ul)           r = r | 2097152;
    if ((long) u == 4294967295L)           r = r | 4194304;
    if ((unsigned char) 300 == 44)         r = r | 8388608;
    /* Mixed long and unsigned int: long can represent it. */
    if (-1L < 1u)                          r = r | 16777216;
    return r;
}
