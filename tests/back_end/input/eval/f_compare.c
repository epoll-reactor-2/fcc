//4095
/* All relational operators, both outcomes, and floats as conditions. */
int main(void) {
    int r = 0;
    volatile double a = 1.0, b = 2.0, n = -2.0, z = 0.0, half = 0.5;

    if (a < b && !(b < a) && !(a < a)) r |= 1;
    if (b > a && !(a > b) && !(a > a)) r |= 2;
    if (a <= b && a <= a && !(b <= a)) r |= 4;
    if (b >= a && a >= a && !(a >= b)) r |= 8;
    if (a == a && !(a == b)) r |= 16;
    if (a != b && !(a != a)) r |= 32;
    if (n < a && n < z && -b == n) r |= 64;
    int c = 0; if (half) c = 1;
    if (c == 1) r |= 128;
    int d = 1; if (z) d = 0;
    if (d == 1) r |= 256;
    if (!z == 1 && !half == 0) r |= 512;
    if ((half && a) == 1 && (z || z) == 0) r |= 1024;
    volatile double x = 3.0; int k = 0; while (x) { x -= 1.0; k++; }
    if (k == 3) r |= 2048;
    return r;
}
