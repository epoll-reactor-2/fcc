//127
/* Partial, designated and brace-elided initializers. */
struct p { int x; int y; };
static int sg[5] = { [3] = 7, [1] = 2 };
static struct p sp[] = { 1, 2, 3 };

int main(void) {
    int r = 0;
    int a[6] = { [4] = 4, 5, [0] = 1 };
    struct p q = { .y = 2 };
    int n[] = { 1, 2, 3, };
    int s = { 9 };

    if (a[0] == 1 && a[4] == 4 && a[5] == 5 && a[2] == 0) r |= 1;
    if (sg[1] == 2 && sg[3] == 7 && sg[4] == 0) r |= 2;
    if (sizeof sp / sizeof sp[0] == 2) r |= 4;
    if (sp[1].x == 3 && sp[1].y == 0) r |= 8;
    if (q.x == 0 && q.y == 2) r |= 16;
    if (sizeof n / sizeof *n == 3) r |= 32;
    if (s == 9) r |= 64;
    return r;
}
