//1
/* Integer promotions and the usual arithmetic conversions. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile unsigned char a = 200, b = 100;
    volatile signed char m = -1;
    volatile unsigned short s = 65535;
    volatile unsigned int u0 = 0, u1 = 1;
    volatile int neg = -1;

    if (sizeof (+m) == sizeof (int)) r |= 1;
    return r;
}
