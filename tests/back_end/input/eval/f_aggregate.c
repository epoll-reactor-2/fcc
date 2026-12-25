//31
/* Floating values in arrays, structs and behind pointers. */
struct vec { float x; float y; double z; };
static struct vec scale(struct vec v, int k) { v.x *= k; v.y *= k; v.z *= k; return v; }
static double g[4] = { 1.5, 2.5 };
static void set(double *p, double v) { *p = v; }

int main(void) {
    int r = 0;
    struct vec v = { 1.5f, -2.0f, 0.25 };
    struct vec w = scale(v, 4);
    float a[5] = { 1, 2, 3, 4, 5 };

    if (w.x == 6.0f && w.y == -8.0f && w.z == 1.0) r |= 1;
    if (v.x == 1.5f && v.z == 0.25) r |= 2;
    if (g[0] + g[1] == 4.0 && g[2] == 0.0 && g[3] == 0.0) r |= 4;
    set(&g[3], 7.5);
    if (g[3] == 7.5) r |= 8;
    float s = 0; for (int i = 0; i < 5; ++i) s += a[i];
    if (s == 15.0f) r |= 16;
    return r;
}
