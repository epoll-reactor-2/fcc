//1
/* Shifts of signed, unsigned and 64-bit values. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile int one = 1, neg = -16, n = 40;
    volatile unsigned int u = 2147483648u;
    volatile unsigned char c = 128;

    if (sizeof (c << 8L) == 4) r |= 1;
    unsigned char d = 129; d <<= 1;
    int e = 3; e <<= 4; e >>= 2;
    return r;
}
