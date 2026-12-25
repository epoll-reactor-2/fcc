//511
/* Function designators, dereferencing and tables. */
static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
typedef int (*op_t)(int, int);
static op_t pick(int i) { return i ? sub : add; }
static int apply(int op(int, int), int a) { return op(a, 1); }
static const op_t table[] = { add, sub };
struct ops { op_t f; };

int main(void) {
    int r = 0;
    op_t p = &add;
    struct ops o = { sub };

    if (p(2, 3) == 5) r |= 1;
    if ((*p)(2, 3) == 5) r |= 2;
    if ((***add)(1, 1) == 2) r |= 4;
    if (pick(1)(9, 4) == 5) r |= 8;
    if (table[1](8, 3) == 5) r |= 16;
    if (apply(sub, 5) == 4) r |= 32;
    if (o.f(1, 2) == -1) r |= 64;
    if (p == add && p != sub) r |= 128;
    if ((0 ? add : sub)(7, 2) == 5) r |= 256;
    return r;
}
