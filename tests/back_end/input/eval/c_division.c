//1023
/* Division and remainder truncate toward zero. */
int main(void) {
    int r = 0;
    volatile int a = 7, b = -7, two = 2, mtwo = -2;
    volatile unsigned int u = 4294967289u;
    volatile long long big = -10000000000LL;

    if (a / two == 3 && a % two == 1) r |= 1;
    if (b / two == -3 && b % two == -1) r |= 2;
    if (a / mtwo == -3 && a % mtwo == 1) r |= 4;
    if (b / mtwo == 3 && b % mtwo == -1) r |= 8;
    if (u / two == 2147483644u && u % two == 1u) r |= 16;
    if (big / 3 == -3333333333LL && big % 3 == -1) r |= 32;
    if ((b / two) * two + b % two == b) r |= 64;
    if (b / 4 == -1 && b % 4 == -3) r |= 128;
    if (b / 8 == 0 && b % 8 == -7) r |= 256;
    int x = 100; x /= 7; x %= 5;
    if (x == 4) r |= 512;
    return r;
}
