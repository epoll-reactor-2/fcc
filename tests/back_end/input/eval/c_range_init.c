//1023
/* GNU range designators: [from ... to] = value. */
enum { n = 7 };
struct pt { int x; int y; };
struct bits { unsigned a : 3; unsigned b : 5; int c; };
struct cfg { const char *name; int v[6]; struct pt p[3]; };

int calls;
int next() { return ++calls; }
int one() { return 1; }
int two() { return 2; }

static int gmem[] = { [0] = 5, [1] = 6, [1 ... n] = 0xFF };
/* Overridden pointers must not leave relocations. */
int (*table[8])() = { [0 ... 7] = one, [3] = two, [5] = 0 };
struct bits gbits[4] = { [0 ... 3] = { 7, 31, 9 }, [1 ... 2] = { 1, 2, 3 }, [2].a = 4 };
struct cfg gcfg[3] = { [0 ... 2] = { .name = "d", .v = { [1 ... 4] = 3 }, .p[0 ... 1].y = 8 }, [1].v[2 ... 3] = 1 };
int grid[3][4] = { [0 ... 1][1 ... 2] = 4, [2] = { [0 ... 3] = 9 } };
struct pt pts[3] = { [0 ... 2] = { 1, 2 }, [1] = { .x = 3 } };

int main() {
    int r = 0;
    int a = 11;
    int b = 22;
    int mem[] = {
        [0] = a,
        [1] = b,
        [1 ... n] = 0xFF
    };
    int tail[] = { [0] = a, [1 ... n] = 1, b };
    int once[5] = { [0 ... 4] = next(), [2] = 50 };
    struct pt s = { 4, 5 };
    struct pt copies[4] = { [0 ... 3] = s, [1 ... 2].y = b };

    if (sizeof mem == 32 && mem[0] == 11 && mem[1] == 255 && mem[7] == 255) r = r | 1;
    if (sizeof gmem == 32 && gmem[0] == 5 && gmem[1] == 255 && gmem[7] == 255) r = r | 2;
    if (table[0]() == 1 && table[3]() == 2 && table[5] == 0 && table[7]() == 1) r = r | 4;
    if (gbits[0].a == 7 && gbits[1].a == 1 && gbits[2].a == 4 && gbits[2].b == 2 && gbits[3].c == 9) r = r | 8;
    if (gcfg[0].v[2] == 3 && gcfg[1].v[2] == 1 && gcfg[1].v[4] == 3 && gcfg[2].p[1].y == 8 && gcfg[2].p[2].y == 0 && gcfg[2].name[0] == 'd') r = r | 16;
    if (grid[0][0] == 0 && grid[1][2] == 4 && grid[1][3] == 0 && grid[2][3] == 9) r = r | 32;
    if (pts[0].y == 2 && pts[1].x == 3 && pts[1].y == 0 && pts[2].x == 1) r = r | 64;
    if (sizeof tail == 36 && tail[7] == 1 && tail[8] == 22) r = r | 128;
    if (calls == 1 && once[0] == 1 && once[2] == 50 && once[4] == 1) r = r | 256;
    if (copies[0].y == 5 && copies[1].y == 22 && copies[2].y == 22 && copies[3].x == 4) r = r | 512;
    return r;
}
