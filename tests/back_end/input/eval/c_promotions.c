//32767
/* Integer promotions and the usual arithmetic conversions. */
int main(void) {
    int r = 0;
    volatile unsigned char a = 200, b = 100;
    volatile signed char m = -1;
    volatile unsigned short s = 65535;
    volatile unsigned int u0 = 0, u1 = 1;
    volatile int neg = -1;

    if (a + b == 300) r |= 1;
    if ((unsigned char) (a + b) == 44) r |= 2;
    if (b - a == -100) r |= 4;
    if (~a == -201) r |= 8;
    if (s + 1 == 65536) r |= 16;
    if (m == neg) r |= 32;
    if ((unsigned char) m == 255) r |= 64;
    if (neg > u0) r |= 128;
    if (u0 - u1 > 0) r |= 256;
    if (-u1 == 4294967295u) r |= 512;
    if (sizeof (a + b) == sizeof (int)) r |= 1024;
    if (sizeof 'a' == sizeof (int)) r |= 2048;
    if (neg + 0L < 0) r |= 4096;
    if ((neg + 0UL) > 0) r |= 8192;
    if (a * b * a == 4000000) r |= 16384;
    return r;
}
