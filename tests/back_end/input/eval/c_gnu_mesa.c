//65535
/* C and GNU constructs met in Mesa. */
struct pt { int x; int y; int z; };
struct vinfo { int n; struct pt attrib[4]; };
union __attribute__((aligned(16))) chan { float f[4]; int i[4]; };
struct vec { _Alignas(16) union chan xyzw[4]; };
enum __attribute__((packed)) prim { PRIM_A, PRIM_B, PRIM_C = 200 };
enum small { SMALL_A = -1, SMALL_B = 100 } __attribute__((packed));
enum plain { PLAIN_A };
struct packed_enums { enum prim p; enum prim q; enum small s; };
struct driver {
    int id;
    struct { const char *name; union { int a; long b; }; } winsys[];
};
typedef float matrix[3][4];

static const struct driver drv = { .id = 3, .winsys = { { .name = "dri", .a = 7 }, { .name = "kms", .b = 9 }, { 0 } } };
static const matrix ident = { { 1, 0, 0, 2 }, { 0, 1, 0, 3 }, { 0, 0, 1, 4 } };
static const int table[3][2] = { { 1, 2 }, { 3, 4 }, { 5, 6 } };
static float rows[2][4] = { { 1, 2, 3, 4 }, { 5, 6, 7, 8 } };

static unsigned long size_of_vinfo(const struct vinfo *v) { return __builtin_offsetof(struct vinfo, attrib[v->n]); }
static unsigned long offset_y(int i) { return __builtin_offsetof(struct vinfo, attrib[i].y); }
static const matrix *pick(int i) { const matrix *m; m = &ident; return i ? m : 0; }
static float through(float (**p)[4], int i, int j) { return (*p)[i][j]; }
static int both(float a, int b) { return a && b; }
static int either(float a, float b) { return a || b; }
static int nested(int n) { int one = 1; if (one) { if (one) { if (one) { n = n + 1; } } } return n; }

int main() {
    int r = 0;
    struct pt a = { 0, 0, 0 };
    struct pt b = { 0, 0, 0 };
    struct pt c = { 1, 2, 3 };
    struct pt arr[3];
    struct vinfo v = { 3 };
    int k = 0;
    _Bool t = 1;
    float (*pr)[4] = rows;
    float (*list[2])[4] = { rows, rows };
    char buf[4] = "abc";
    char *p = buf + 2;

    a = b = c;
    if (a.x == 1 && a.z == 3 && b.y == 2) r = r | 1;
    arr[k] = arr[k + 1] = arr[2] = a;
    if (arr[0].z == 3 && arr[1].y == 2 && arr[2].x == 1) r = r | 2;
    if (size_of_vinfo(&v) == 40 && offset_y(1) == 20) r = r | 4;
    if (_Alignof(union chan) == 16 && _Alignof(struct vec) == 16 && _Alignof(struct pt) == 4 && _Alignof(char[8]) == 1) r = r | 8;
    if (sizeof(enum prim) == 1 && sizeof(enum small) == 1 && sizeof(enum plain) == 4) r = r | 16;
    enum prim big = PRIM_C;
    enum small neg = SMALL_A;
    if (sizeof(struct packed_enums) == 3 && big == 200 && neg < 0) r = r | 32;
    if (drv.id == 3 && drv.winsys[0].a == 7 && drv.winsys[1].b == 9 && drv.winsys[1].name[0] == 'k' && !drv.winsys[2].name) r = r | 64;
    if ((*pick(1))[1][3] == 3.0f && (*pick(1))[2][2] == 1.0f && pick(0) == 0) r = r | 128;
    if (table[2][t] == 6 && table[t][t] == 4 && table[t][0] == 3) r = r | 256;
    if (through(&pr, 1, 2) == 7.0f && list[1][0][3] == 4.0f) r = r | 512;
    if (both(0.5f, 1) == 1 && both(0.0f, 1) == 0 && either(0.0f, 0.25f) == 1 && either(0.0f, 0.0f) == 0) r = r | 1024;
    p = p - 0;
    if (*p == 'c' && *(p + 0) == 'c') r = r | 2048;
    if (!"message") r = 0;
    if ("message") r = r | 4096;
    if (nested(41) == 42) r = r | 8192;
    float x = 2.75f;
    unsigned long ul = x * 2;
    int in = x + 1.5f;
    if (ul == 5 && in == 4) r = r | 16384;
    if (sizeof(list) == 16 && sizeof(*list[0]) == 16 && list[0] == rows && rows == pr) r = r | 32768;
    _Bool flags[3] = { in, 0, x };
    int ints[2] = { x, 3.5 };
    if (flags[0] != 1 || flags[1] != 0 || flags[2] != 1 || ints[0] != 2 || ints[1] != 3) r = 0;
    return r;
}
