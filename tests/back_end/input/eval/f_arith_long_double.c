//65535
/* Arithmetic on long double. volatile keeps the operations at run time. */
int main(void) {
    int r = 0;
    volatile long double a = 8.0, h = 0.5, q = 0.25, m = -8.0, t = 0.75, z = 0.0, big = 1048576.0;

    if (a + h == 8.5) r |= 1;
    if (a - m == 16.0) r |= 2;
    if (a * m == -64.0) r |= 4;
    if (a / q == 32.0) r |= 8;
    if (q / a == 0.03125) r |= 16;
    if (h - t == -0.25) r |= 32;
    if (m * m == 64.0) r |= 64;
    if (a / m == -1.0) r |= 128;
    if (big * big == 1099511627776.0) r |= 256;
    if (big + q - big == q) r |= 512;
    if (-a == m) r |= 1024;
    if (z * m == 0.0) r |= 2048;
    if (a + z == a) r |= 4096;
    if ((a + h) * q - t == 1.375) r |= 8192;
    if (a - h - q == 7.25) r |= 16384;
    if (a / h / q == 64.0) r |= 32768;
    return r;
}
