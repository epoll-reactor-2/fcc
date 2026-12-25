//2047
/* Prefix and postfix increment, also through pointers and members. */
struct s { int n; unsigned char c; };
static int calls;
static int idx(void) { calls++; return 1; }

int main(void) {
    int r = 0;
    int a[4] = { 10, 20, 30, 40 };
    int *p = a;
    struct s s = { 0, 255 };
    int i = 5;

    int x = i++;
    if (x == 5 && i == 6) r |= 1;
    int y = ++i;
    if (y == 7 && i == 7) r |= 2;
    int z = *p++;
    if (z == 10 && *p == 20) r |= 4;
    int w = *++p;
    if (w == 30) r |= 8;
    (*p)++;
    if (a[2] == 31) r |= 16;
    int q = ++*p;
    if (q == 32 && a[2] == 32) r |= 32;
    int o = s.c++;
    if (o == 255 && s.c == 0) r |= 64;
    --s.c; s.n--;
    if (s.c == 255 && s.n == -1) r |= 128;
    a[idx()] += 5;
    if (a[1] == 25 && calls == 1) r |= 256;
    a[idx()]++;
    if (a[1] == 26 && calls == 2) r |= 512;
    p = a + 3; p--; --p;
    if (*p == 26) r |= 1024;
    return r;
}
