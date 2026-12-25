//15
/* unsigned long values above LONG_MAX need special conversion code. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile unsigned long u = 1UL << 63;
    volatile unsigned long max = ~0UL;
    volatile double d = 9223372036854775808.0;

    if ((double) u == 9223372036854775808.0) r |= 1;
    if ((double) max == 18446744073709551616.0) r |= 2;
    if ((float) u == 9223372036854775808.0f) r |= 4;
    if ((unsigned long) (d * 1.5) == 13835058055282163712UL) r |= 8;
    return r;
}
