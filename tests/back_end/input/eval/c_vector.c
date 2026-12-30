//137
/* GNU vectors: subscripts, copies, conversions and calls. */
typedef int       v4si __attribute__((vector_size(16)));
typedef long long v2di __attribute__((__vector_size__(4 * sizeof (int)), __may_alias__));

struct holder { char c; v4si v; int tail; };

static v4si global = {1, -2, 3};

static v4si twice(v4si a) {
    for (int i = 0; i < 4; i++)
        a[i] *= 2;
    return a;
}

static int sum(const v4si *p, int n) {
    int s = 0;
    for (int k = 0; k < n; k++)
        for (int i = 0; i < 4; i++)
            s += p[k][i];
    return s;
}

int main(void) {
    v4si a = {1, 2, 3, 4};
    v4si b = a;
    v4si arr[2] = {{1, 2, 3, 4}, {5, 6, 7, 8}};
    v2di wide = {-1, 5};
    struct holder h = {'x', {5, 6, 7, 8}, 9};
    int *p = &b[1];
    int j = 2;

    if (sizeof (v4si) != 16 || sizeof (a[0]) != 4 || sizeof (struct holder) != 48)
        return 1;
    if (global[0] != 1 || global[1] != -2 || global[3] != 0)
        return 2;
    a[j] += 5;
    a[3]++;
    *p = 70;
    if (a[1] != 2 || a[2] != 8 || a[3] != 5 || b[1] != 70 || b[2] != 3)
        return 3;
    if (twice(a)[2] != 16 || a[2] != 8)
        return 4;
    if (((v4si) wide)[1] != -1 || ((v4si) wide)[2] != 5)
        return 5;
    h.v[1] = 60;
    if (h.v[0] != 5 || h.v[1] != 60 || h.v[2] != 7 || h.tail != 9)
        return 6;
    return sum(arr, 2) + sum(&b, 1) + (int) wide[1] + twice(b)[0] + a[j] + 8;
}
