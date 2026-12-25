//1
/* Assignment copies, nested and array members, by-value semantics. Checks fcc currently fails. */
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
    struct out c = bump(a);
    a.next = &b;
    clobber(g);
    struct big h; h = g = make(1);
    if (h.e == 5 && g.a == 1) r |= 1;
    struct out *p = &a; p->next->n = 77;
    return r;
}
