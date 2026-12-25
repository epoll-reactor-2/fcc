//16383
/* Values at the edges of the integer types. No signed overflow. */
int main(void) {
    int r = 0;
    volatile int max = 2147483647, min = -2147483647 - 1;
    volatile long lmax = 9223372036854775807L;
    volatile unsigned int u = 4294967295u;
    volatile short s = 32767;
    volatile signed char c = 127;

    if (min < 0 && max > 0) r |= 1;
    if (min + max == -1) r |= 2;
    if (u + 1u == 0u) r |= 4;
    if ((unsigned int) max + 1u == 2147483648u) r |= 8;
    if (lmax > max) r |= 16;
    if (max + 1L == 2147483648L) r |= 32;
    if ((short) (s + 1) == -32768) r |= 64;
    if ((signed char) (c + 1) == -128) r |= 128;
    if ((long) min == -2147483648L) r |= 256;
    if ((unsigned long) u + 1 == 4294967296UL) r |= 512;
    if (min / 2 == -1073741824) r |= 1024;
    if (sizeof (2147483648) == 8 && sizeof (2147483647) == 4) r |= 2048;
    if (sizeof 1u == 4 && sizeof 1ll == 8) r |= 4096;
    unsigned int h = 2166136261u; h ^= 'a'; h *= 16777619u;
    if (h == 0xe40c292cu) r |= 8192;
    return r;
}
