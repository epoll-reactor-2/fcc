//1023
/* Sequence points and operands that must not be evaluated. */
static int n;
static int hit(int v) { n = n * 10 + v; return v; }

int main(void) {
    int r = 0;
    volatile int zero = 0;
    int k = 0;

    hit(0) && hit(1);
    if (n == 0) r |= 1;
    n = 0; hit(2) || hit(3);
    if (n == 2) r |= 2;
    n = 0; hit(1) && hit(0) && hit(2);
    if (n == 10) r |= 4;
    n = 0; zero ? hit(1) : hit(2);
    if (n == 2) r |= 8;
    n = 0; int c = (hit(1), hit(2), hit(3));
    if (n == 123 && c == 3) r |= 16;
    int s = sizeof (k++);
    if (s == 4 && k == 0) r |= 32;
    int t = sizeof (hit(9) + 0L); n = 0;
    if (t == 8 && n == 0) r |= 64;
    if ((zero != 0 && 1 / zero) == 0) r |= 128;
    if ((zero == 0 || 1 / zero) == 1) r |= 256;
    if ((5 && 7) == 1 && (0 || -3) == 1 && !!42 == 1) r |= 512;
    return r;
}
