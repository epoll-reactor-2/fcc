//1023
/* Shifts of signed, unsigned and 64-bit values. */
int main(void) {
    int r = 0;
    volatile int one = 1, neg = -16, n = 40;
    volatile unsigned int u = 2147483648u;
    volatile unsigned char c = 128;

    if ((one << 30) == 1073741824) r |= 1;
    if ((neg >> 2) == -4) r |= 2;
    if ((u >> 31) == 1u) r |= 4;
    if ((1L << n) == 1099511627776L) r |= 8;
    if (((long) one << n >> n) == 1) r |= 16;
    if ((c << 1) == 256) r |= 32;
    if ((u << 1) == 0u) r |= 64;
    if (sizeof (1L << c) == 8) r |= 128;
    unsigned char d = 129; d <<= 1;
    if (d == 2) r |= 256;
    int e = 3; e <<= 4; e >>= 2;
    if (e == 12) r |= 512;
    return r;
}
