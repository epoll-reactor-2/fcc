//7
/* Floating arguments and results, register and stack passing. Checks fcc currently fails. */
static float addf(float a, float b) { return a + b; }
static double mix(int a, double b, char c, float d, long e, double f) {
    return (double) a + b * 10.0 + (double) c * 100.0 + (double) d * 1000.0 + (double) e * 10000.0 + f * 100000.0;
}
static double ten(double a, double b, double c, double d, double e,
                  double f, double g, double h, double i, double j) {
    return a - b + c - d + e - f + g - h + i * 100.0 + j * 1000.0;
}
static double power(double b, int n) { return n == 0 ? 1.0 : b * power(b, n - 1); }
static int trunc_ret(double x) { return x; }
static double widen(int x) { return x; }

int main(void) {
    int r = 0;
    volatile double one = 1.0;

    if (mix(1, 2.0, 3, 4.0f, 5, 6.0) == 654321.0) r |= 1;
    if (ten(one, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0) == 10896.0) r |= 2;
    if (addf(addf(1, 2), addf(3, 4)) == 10.0f) r |= 4;
    double keep = one * 2.0; double s = power(2.0, 4) + keep;
    return r;
}
