//21273
/* Conditional operator with structure operands. */
struct v { long x; long y; long z; };

static struct v make(long x) {
    struct v r = { x, x * 2, x * 3 };
    return r;
}

static struct v pick(int ok, struct v a) {
    return ok ? a : make(7);
}

int main(void) {
    struct v a = make(1);
    struct v b = pick(0, a);
    struct v c = pick(1, a);
    struct v d;
    d = b.x > c.x ? b : c;
    struct v e = c.y == 2 ? make(100) : d;
    return (int) (b.z * 1000 + c.y * 100 + d.x * 10 + e.z / 100);
}
