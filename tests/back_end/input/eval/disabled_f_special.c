//7
/* NaN, infinity and signed zero. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile double z = 0.0, nz = -0.0, one = 1.0;
    double nan = z / z, inf = one / z;

    if (inf > 1e308) r |= 1;
    if (-inf < -1e308) r |= 2;
    if (one / -z < 0.0) r |= 4;
    return r;
}
