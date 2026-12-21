//1015
struct point {
    char tag;
    int x;
    long y;
};

struct shape {
    int kind;
    struct point center;
    struct point *next;
    int sizes[3];
    union {
        int i;
        float f;
    } u;
    union {
        long as_long;
        char bytes[8];
    };
};

struct shape global_shape;

int len(const char *s) {
    int n = 0;
    while (s[n])
        ++n;
    return n;
}

int main() {
    int r = 0;
    struct shape s;
    struct point pts[4];
    struct point *p = &pts[0];
    int nums[5];
    int grid[3][4];
    const char *names[2];

    s.kind = 7;
    s.center.x = 10;
    s.center.y = 3000000000L;
    s.center.tag = 'c';
    s.sizes[2] = 5;
    s.u.i = 0x3f800000;
    s.as_long = 0x0102030405060708L;
    if (s.kind == 7 && s.center.x == 10 && s.center.y == 3000000000L && s.center.tag == 'c') r = r | 1;
    if (s.sizes[2] == 5 && s.u.f == 1.0) r = r | 2;
    if (s.bytes[0] == 8 && s.bytes[7] == 1) r = r | 4;
    if (sizeof(struct point) == 16 && sizeof(struct shape) == 64 && sizeof s.u == 4) r = r | 8;

    for (int i = 0; i < 4; ++i) {
        pts[i].x = i * 10;
        pts[i].y = i;
    }
    p->x = p->x + 1;
    ++p;
    p->tag = 'q';
    if (pts[0].x == 1 && pts[1].tag == 'q' && (p + 2)->x == 30 && p - &pts[0] == 1) r = r | 16;
    s.next = &pts[3];
    if (s.next->y == 3) r = r | 32;

    for (int i = 0; i < 5; ++i)
        nums[i] = i * i;
    int *q = nums;
    q = q + 2;
    q++;
    if (*q == 9 && *(nums + 4) == 16 && q[-1] == 4) r = r | 64;

    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 4; ++j)
            grid[i][j] = i * 10 + j;
    if (grid[2][3] == 23 && grid[1][0] == 10) r = r | 128;

    names[0] = "zero";
    names[1] = "one";
    if (names[1][0] == 'o' && len(names[0]) == 4) r = r | 256;

    global_shape.center.x = 42;
    struct shape *gp = &global_shape;
    if (gp->center.x == 42) r = r | 512;
    return r;
}
