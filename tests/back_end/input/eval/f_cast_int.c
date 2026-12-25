//63
/* Conversions between integers and floating point. */
int main(void) {
    int r = 0;
    volatile int i = -65535;
    volatile unsigned int u = 4294967295u;
    volatile long long ll = 1099511627776LL;
    volatile char c = -2;
    volatile unsigned char uc = 255;
    volatile double pos = 2.9, neg = -2.9;
    volatile float f = 3.75f;

    if ((double) i == -65535.0) r |= 1;
    if ((float) i == -65535.0f) r |= 2;
    if ((double) c == -2.0) r |= 4;
    if ((float) uc == 255.0f) r |= 8;
    if ((unsigned int) (pos * 1e9) == 2900000000u) r |= 16;
    if ((char) (pos * 40.0) == 116) r |= 32;
    return r;
}
