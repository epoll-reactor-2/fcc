//2047
/* Conversions between integers and floating point. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile int i = -65535;
    volatile unsigned int u = 4294967295u;
    volatile long long ll = 1099511627776LL;
    volatile char c = -2;
    volatile unsigned char uc = 255;
    volatile double pos = 2.9, neg = -2.9;
    volatile float f = 3.75f;

    if ((double) u == 4294967295.0) r |= 1;
    if ((double) ll == 1099511627776.0) r |= 2;
    if ((long long) (double) ll == ll) r |= 4;
    if ((int) pos == 2) r |= 8;
    if ((int) neg == -2) r |= 16;
    if ((int) f == 3) r |= 32;
    if ((long long) (neg * 1e10) == -29000000000LL) r |= 64;
    if ((_Bool) (pos - pos) == 0 && (_Bool) 0.5 == 1) r |= 128;
    if (i + 0.5 == -65534.5) r |= 256;
    int k = 7; k += 0.9;
    if (k == 7) r |= 512;
    int m = 10; m *= 0.25;
    if (m == 2) r |= 1024;
    return r;
}
