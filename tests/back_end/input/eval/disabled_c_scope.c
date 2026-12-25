//7
/* Shadowing, static locals and block lifetime. Checks fcc currently fails. */
int x = 100;
static int counter(void) { static int n = 5; return ++n; }
static int other(void) { static int n; return n += 2; }
static int get_global(void) { return x; }

int main(void) {
    int r = 0;
    int x = 1;

    { int x = 2; { int x = 3; x++; } x += 10; x++; }
    if (x == 1) r |= 1;
    int seen; { int x = 2; { int x = 3; seen = x; } seen = seen * 10 + x; }
    if (seen == 32) r |= 2;
    { extern int x; x++; }
    int a = counter(); int b = counter();
    int c = other(); int d = other();
    int s = 0; for (int x = 0; x < 3; ++x) s += x;
    if (s == 3 && x == 1) r |= 4;
    return r;
}
