//7
/* Rounding, and float versus double precision. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile double a = 0.1, b = 0.2, one = 1.0, three = 3.0;
    volatile float fa = 0.1f, big = 16777216.0f;
    volatile double dbig = 9007199254740992.0;

    if (a + b != 0.3) r |= 1;
    if (fa != a) r |= 2;
    volatile float s = big + 1.0f;
    if ((float) (one / three) != one / three) r |= 4;
    float sum = 0.0f; for (int i = 0; i < 10; ++i) sum += fa;
    return r;
}
