//127
/* Assignment copies, nested and array members, by-value semantics. */
struct in { char tag; int v[3]; };
struct out { struct in in; long n; struct out *next; };
static struct out bump(struct out o) { o.in.v[0]++; o.n++; return o; }
struct big { long a, b, c, d, e; };
static struct big make(long s) { struct big b = { s, s + 1, s + 2, s + 3, s + 4 }; return b; }
static void clobber(struct big b) { b.a = -1; }

int main(void) {
    int r = 0;
    struct out a = { { 'x', { 1, 2, 3 } }, 10, 0 };
    struct out b = a;
    struct big g = make(5);

    b.in.v[1] = 99;
    if (a.in.v[1] == 2 && b.in.v[1] == 99) r |= 1;
    struct out c = bump(a);
    if (c.in.v[0] == 2 && c.n == 11 && a.in.v[0] == 1 && a.n == 10) r |= 2;
    a.next = &b;
    if (a.next->in.v[1] == 99 && (*a.next).in.tag == 'x') r |= 4;
    if (g.a == 5 && g.e == 9) r |= 8;
    if (make(100).c == 102) r |= 16;
    clobber(g);
    if (g.a == 5) r |= 32;
    struct out *p = &a; p->next->n = 77;
    if (b.n == 77) r |= 64;
    return r;
}
