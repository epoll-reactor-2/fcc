//255
struct point { int x; int y; };
struct config {
    const char *name;
    int level;
    struct point origin;
    int flags[3];
    char tag[8];
};
union value { int i; char c; };

static struct config defaults = { .name = "default", .level = 3, .origin = { 1, 2 }, .flags = { [2] = 9 }, .tag = "abc" };
const struct point table[] = { { 1, 2 }, { 3, 4 }, 5, 6 };
static int counts[5] = { [1] = 10, [3] = 30 };

int len(const char *s) { int n = 0; while (s[n]) ++n; return n; }

int sum(const struct point *p) { return p->x + p->y; }

int main() {
    int r = 0;
    struct config c = { "local", 7, { 10, 20 }, { 1, 2, 3 } };
    struct config d = defaults;
    struct point p = { .y = 5 };
    union value v = { 65 };
    struct point q;

    if (c.level == 7 && c.origin.y == 20 && c.flags[2] == 3 && c.tag[0] == 0 && len(c.name) == 5) r = r | 1;
    if (d.level == 3 && d.origin.x == 1 && d.flags[2] == 9 && d.flags[0] == 0 && d.tag[2] == 'c' && len(d.name) == 7) r = r | 2;
    if (p.x == 0 && p.y == 5 && v.c == 'A') r = r | 4;
    if (table[2].x == 5 && table[2].y == 6 && sizeof table == 24) r = r | 8;
    if (counts[1] == 10 && counts[3] == 30 && counts[4] == 0) r = r | 16;
    q = c.origin;
    q.x = q.x + 1;
    if (q.x == 11 && c.origin.x == 10) r = r | 32;
    if (sum(&(struct point) { 30, 12 }) == 42) r = r | 64;
    struct point arr[2];
    arr[1] = q;
    if (arr[1].y == 20) r = r | 128;
    return r;
}
