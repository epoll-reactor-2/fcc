//127
/* Pointers to functions: declarators, typedefs, tables,
   calls through pointers and function designators. */
typedef int binop(int, int);
typedef long (*unop)(long);
struct ops { const char *name; binop *apply; unop neg; };
static int add(int a, int b) { return a + b; }
static int mul(int a, int b) { return a * b; }
static long negate(long x) { return -x; }
static struct ops table[2] = { { "add", add, negate }, { "mul", &mul, 0 } };

int apply(int (*f)(int, int), int a, int b) { return f(a, b); }

static void sort(int *a, int n, int (*less)(int, int)) {
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (less(a[j], a[i])) {
                int t = a[i];
                a[i] = a[j];
                a[j] = t;
            }
}

static int greater(int l, int r) { return l > r; }

int main(void) {
    int r = 0;
    int (*fp)(int, int) = add;
    if (fp(2, 3) == 5) r |= 1;
    fp = &mul;
    if ((*fp)(2, 3) == 6) r |= 2;
    if (apply(add, 4, 5) == 9) r |= 4;
    if (table[1].apply(3, 4) == 12) r |= 8;
    struct ops *o = &table[0];
    if (o->neg(7) == -7 && o->apply(1, 1) == 2) r |= 16;
    int a[5] = { 5, 3, 9, 1, 7 };
    sort(a, 5, greater);
    if (a[0] == 9 && a[4] == 1) r |= 32;
    binop *ops[2] = { add, mul };
    if (ops[0](1, 2) + ops[1](3, 3) == 12 && table[1].neg == 0) r |= 64;
    return r;
}
