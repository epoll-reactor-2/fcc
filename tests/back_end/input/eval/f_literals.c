//511
/* Decimal and hexadecimal floating literals, constant expressions. */
int main(void) {
    int r = 0;
    volatile double half = 0x1p-1;

    if (half == .5) r |= 1;
    if (0x1.2p3 == 9.0) r |= 2;
    if (0x1.4p2 == 5.0) r |= 4;
    if (0x1.8p0 == 1.5) r |= 8;
    if (0xAp-1 == 5.0) r |= 16;
    if (1e3 == 1000.) r |= 32;
    if (2.5E-1 == 0.25) r |= 64;
    if (1.5f == 1.5 && 1.5F == 1.5L) r |= 128;
    if (half + 0x1p-2 + 0x1p-3 + 0x1p-4 == 0x1.ep-1) r |= 256;
    return r;
}
