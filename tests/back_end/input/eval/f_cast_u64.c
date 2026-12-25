//1
/* unsigned long values above LONG_MAX need special conversion code. */
int main(void) {
    int r = 0;
    volatile unsigned long u = 1UL << 63;
    volatile unsigned long max = ~0UL;
    volatile double d = 9223372036854775808.0;

    if ((unsigned long) d == u) r |= 1;
    return r;
}
