//127
/* Conversions to _Bool make 0 or 1, _Bool is promoted to int,
   pointers and characters are conditions. */
struct n { int v; };
static _Bool even(int x) { return !(x & 1); }
static _Bool flag(int x) { return x & 4; }
static int count(_Bool b) { return b + b; }
int main(void) {
    int r = 0;
    _Bool changed = 0;
    changed |= even(3);
    changed |= even(4);
    if (changed == 1) r |= 1;
    _Bool b = 256;
    if (b) r |= 2;
    if (flag(12) == 1 && count(7) == 2) r |= 4;
    struct n x = { 3 };
    struct n *p = &x;
    struct n *q = p ? p : 0;
    if (q && q->v == 3) r |= 8;
    const char *s = r ? "yes" : (char *) 0;
    if (s[0] == 'y') r |= 16;
    long w = r > 0 ? 5000000000L : 1;
    if (w == 5000000000L) r |= 32;
    char c = 'c';
    if (c && p) r |= 64;
    return r;
}
