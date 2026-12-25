//8191
/* Operator precedence and associativity traps. */
int main(void) {
    int r = 0;
    volatile int a = 6, b = 3, c = 1;

    if ((a & b == 3) == 0) r |= 1;
    if (a + b << c == 18) r |= 2;
    if ((a | b ^ c & b) == 6) r |= 4;
    if (a - b - c == 2) r |= 8;
    if (a / b * c == 2) r |= 16;
    if (-a % 4 == -2) r |= 32;
    if (!a + 1 == 1) r |= 64;
    if ((~c & 3 == 3) == 0) r |= 128;
    int x, y; x = y = a + 1;
    if (x == 7 && y == 7) r |= 256;
    if ((a > b > c) == 0) r |= 512;
    int z = c ? b : c ? a : 0;
    if (z == 3) r |= 1024;
    if (a - -b == 9) r |= 2048;
    int *p; int v = 5; p = &v;
    if (a**p == 30) r |= 4096;
    return r;
}
