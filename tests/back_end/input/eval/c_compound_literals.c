//7
/* Compound literals as values, lvalues and arguments. */
struct p { int x; int y; };
static int sum(struct p p) { return p.x + p.y; }
static int first(const int *a) { return a[0]; }

int main(void) {
    int r = 0;
    if (sum((struct p) { 3, 4 }) == 7) r |= 1;
    if (first((int[]) { 8, 9 }) == 8) r |= 2;
    struct p *q = &(struct p) { .y = 5 }; q->x = 2;
    if (q->x == 2 && q->y == 5) r |= 4;
    return r;
}
