//4095
/* NaN, infinity and signed zero. */
int main(void) {
    int r = 0;
    volatile double z = 0.0, nz = -0.0, one = 1.0;
    double nan = z / z, inf = one / z;

    if (nan != nan) r |= 1;
    if (!(nan == nan)) r |= 2;
    if (!(nan < one) && !(nan > one)) r |= 4;
    if (!(nan <= one) && !(nan >= one)) r |= 8;
    if (inf + one == inf) r |= 16;
    if (one / inf == 0.0) r |= 32;
    if (z == nz) r |= 64;
    if (one / nz < 0.0) r |= 128;
    if (one / z > 0.0) r |= 256;
    if (one / (nz * nz) > 0.0) r |= 512;
    if ((inf - inf) != (inf - inf)) r |= 1024;
    if ((nan ? 1 : 0) == 1) r |= 2048;
    return r;
}
