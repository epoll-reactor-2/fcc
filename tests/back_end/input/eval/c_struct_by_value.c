//15
struct vec { long x; long y; long z; };
struct pair { int a; int b; };

struct vec make(long x, long y, long z) {
    struct vec v;
    v.x = x;
    v.y = y;
    v.z = z;
    return v;
}

struct vec add(struct vec l, struct vec r) {
    l.x += r.x;
    l.y += r.y;
    l.z += r.z;
    return l;
}

struct pair swap(struct pair p) {
    struct pair q = { p.b, p.a };
    return q;
}

long dot(struct vec a, struct vec b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

int main() {
    int r = 0;
    struct vec a = make(1, 2, 3);
    struct vec b = make(10, 20, 30);
    struct vec c = add(a, b);
    if (c.x == 11 && c.y == 22 && c.z == 33 && a.x == 1) r = r | 1;
    if (dot(a, b) == 140 && add(a, a).z == 6) r = r | 2;
    struct pair p = { 1, 2 };
    p = swap(p);
    if (p.a == 2 && p.b == 1) r = r | 4;
    if (make(5, 6, 7).y == 6) r = r | 8;
    return r;
}
