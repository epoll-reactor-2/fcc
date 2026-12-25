//15
/* Shadowing, static locals and block lifetime. */
int x = 100;
static int counter(void) { static int n = 5; return ++n; }
static int other(void) { static int n; return n += 2; }
static int get_global(void) { return x; }

int main(void) {
    int r = 0;
    int x = 1;

    if (x == 1 && get_global() == 100) r |= 1;
    { extern int x; x++; }
    if (get_global() == 101) r |= 2;
    int a = counter(); int b = counter();
    if (a == 6 && b == 7) r |= 4;
    int c = other(); int d = other();
    if (c == 2 && d == 4) r |= 8;
    return r;
}
