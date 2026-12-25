//2047
/* Pointer arithmetic, differences, comparisons and aliases of indexing. */
struct wide { long a; char b; };

int main(void) {
    int r = 0;
    int a[5] = { 1, 2, 3, 4, 5 };
    struct wide w[3];
    int *p = a + 2;
    int **pp = &p;

    if (p[-1] == 2 && p[-2] == 1) r |= 1;
    if (&a[4] - a == 4) r |= 2;
    if (a - &a[3] == -3) r |= 4;
    if (&w[2] - &w[0] == 2) r |= 8;
    if ((char *) &w[1] - (char *) &w[0] == sizeof (struct wide)) r |= 16;
    if (p > a && p <= &a[2] && p != 0) r |= 32;
    if (*(a + 5 - 1) == 5) r |= 64;
    (*pp)++;
    if (*p == 4) r |= 128;
    p += 1;
    if (**pp == 5) r |= 256;
    p -= 4;
    if (p == a) r |= 512;
    int *end = a + 5, s = 0; for (int *i = a; i != end; ++i) s += *i;
    if (s == 15) r |= 1024;
    return r;
}
