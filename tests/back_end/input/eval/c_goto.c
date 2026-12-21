//54204
/* goto and labels: forward and backward jumps, cleanup
   pattern, label at the end of block. */
static int find(int *a, int n, int v) {
    int i = 0;
again:
    if (i == n)
        goto not_found;
    if (a[i] == v)
        goto found;
    ++i;
    goto again;
found:
    return i;
not_found:
    return -1;
}

static int cleanup(int fail) {
    int r = 1;
    if (fail)
        goto out;
    r = r + 10;
out:
    r = r + 100;
    return r;
}

static void skip(int *x) {
    if (*x > 3)
        goto end;
    *x = *x * 2;
end:
    ;
}

int main(void) {
    int a[5] = { 4, 8, 15, 16, 23 };
    int x = 2, y = 5;
    skip(&x);
    skip(&y);
    return find(a, 5, 15) + find(a, 5, 42) * 10 + cleanup(0) + cleanup(1) + x * 1000 + y * 10000;
}
