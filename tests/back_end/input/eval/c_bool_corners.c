//3
/* _Bool holds only 0 or 1. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile int n = 256;
    volatile double d = 0.0;
    int x;

    _Bool a = n;
    _Bool b = &x;
    _Bool c = d;
    _Bool e = 0.001;
    _Bool f = 0; f += 2;
    if (f == 1) r |= 1;
    _Bool g = 1; g++;
    if (g == 1) r |= 2;
    return r;
}
