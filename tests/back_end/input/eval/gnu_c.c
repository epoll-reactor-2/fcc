//0
/* GNU and C constructs met in sqlite3: typeof, pointers to
   functions returning pointers to functions, null pointer
   constant returned, declarations before the first case. */

int seven() { return 7; }

/* Function returning pointer to function. */
int (*pick(int k))() {
    if (k)
        return seven;
    return 0;
}

struct vfs {
    /* Pointer to function returning pointer to function. */
    int (*(*sym)(int))();
};

int *find(int *p, int n, int v) {
    for (int i = 0; i < n; ++i)
        if (p[i] == v)
            return &p[i];
    return 0;
}

int rule(int r) {
    switch (r) {
        int m;
    case 0:
        m = 10;
        return m;
    case 1:
        m = 20;
        return m + 1;
    default:
        return -1;
    }
}

int main() {
    struct vfs v;
    int (*(*get)(int))() = pick;
    v.sym = pick;
    if (get(1)() != 7) return 1;
    if (v.sym(1)() + 1 != 8) return 2;
    if (get(0) != 0) return 3;

    long big = 5000000000;
    typeof(big) c = big + 1;
    __typeof__(c) *pc = &c;
    int arr[4] = {1, 2, 3, 4};
    __typeof(arr) copy;
    if (*pc != 5000000001) return 4;
    if (sizeof(copy) != sizeof(arr)) return 5;
    copy[0] = 9;
    if (copy[0] != 9) return 6;

    if (find(arr, 4, 3) != &arr[2]) return 7;
    if (find(arr, 4, 8) != 0) return 8;

    if (rule(0) != 10) return 9;
    if (rule(1) != 21) return 10;
    if (rule(5) != -1) return 11;
    return 0;
}
