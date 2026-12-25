//1
/* Pointer arithmetic, differences, comparisons and aliases of indexing. Checks fcc currently fails. */
struct wide { long a; char b; };

int main(void) {
    int r = 0;
    int a[5] = { 1, 2, 3, 4, 5 };
    struct wide w[3];
    int *p = a + 2;
    int **pp = &p;

    if (2[a] == 3 && 1[p] == 4) r |= 1;
    (*pp)++;
    p += 1;
    p -= 4;
    int *end = a + 5, s = 0; for (int *i = a; i != end; ++i) s += *i;
    return r;
}
