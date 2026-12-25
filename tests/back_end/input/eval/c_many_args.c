//15
/* Arguments that do not fit in registers, with narrow types. */
static long f(char a, short b, int c, long d, unsigned char e, int f_, signed char g, long h, short i) {
    return a + 2L * b + 3L * c + 4 * d + 5L * e + 6L * f_ + 7L * g + 8 * h + 9L * i;
}
static int eight(int a, int b, int c, int d, int e, int f_, int g, int h) { return g * 10 + h; }

int main(void) {
    int r = 0;
    if (f(1, 1, 1, 1, 1, 1, 1, 1, 1) == 45) r |= 1;
    if (f(-1, -2, 3, 10000000000L, 255, 6, -7, 8, -9) == 40000001249L) r |= 2;
    if (eight(1, 2, 3, 4, 5, 6, 7, 8) == 78) r |= 4;
    if (eight(eight(0, 0, 0, 0, 0, 0, 0, 1), 0, 0, 0, 0, 0, 2, 3) == 23) r |= 8;
    return r;
}
