//127
/* Rounding, and float versus double precision. */
int main(void) {
    int r = 0;
    volatile double a = 0.1, b = 0.2, one = 1.0, three = 3.0;
    volatile float fa = 0.1f, big = 16777216.0f;
    volatile double dbig = 9007199254740992.0;

    if (a + b == 0.30000000000000004) r |= 1;
    if (fa == 0.1f) r |= 2;
    if ((float) a == fa) r |= 4;
    volatile float s = big + 1.0f;
    if (s == 16777216.0f) r |= 8;
    if (big + 1.0 == 16777217.0) r |= 16;
    if (dbig + one == dbig) r |= 32;
    float sum = 0.0f; for (int i = 0; i < 10; ++i) sum += fa;
    if (sum != 1.0f && sum > 0.999f && sum < 1.001f) r |= 64;
    return r;
}
