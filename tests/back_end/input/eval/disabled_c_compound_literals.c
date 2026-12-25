//7
/* Compound literals as values, lvalues and arguments. Checks fcc currently fails. */
struct p { int x; int y; };
static int sum(struct p p) { return p.x + p.y; }
static int first(const int *a) { return a[0]; }

int main(void) {
    int r = 0;
    if ((int[]) { 1, 2, 3 }[2] == 3) r |= 1;
    if (sizeof (int[]) { 1, 2, 3 } == 12) r |= 2;
    struct p *q = &(struct p) { .y = 5 }; q->x = 2;
    if ((int) { 6 } == 6) r |= 4;
    return r;
}
