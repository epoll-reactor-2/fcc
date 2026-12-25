//31
/* Floating arguments and results, register and stack passing. */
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

    if (addf(1.5f, 2.25f) == 3.75f) r |= 1;
    if (power(1.5, 3) == 3.375) r |= 2;
    if (trunc_ret(-7.9) == -7) r |= 4;
    if (widen(9) / 2.0 == 4.5) r |= 8;
    double keep = one * 2.0; double s = power(2.0, 4) + keep;
    if (s == 18.0 && keep == 2.0) r |= 16;
    return r;
}
