//3
/* Floating values in arrays, structs and behind pointers. Checks fcc currently fails. */
struct vec { float x; float y; double z; };
static struct vec scale(struct vec v, int k) { v.x *= k; v.y *= k; v.z *= k; return v; }
static double g[4] = { 1.5, 2.5 };
static void set(double *p, double v) { *p = v; }

int main(void) {
    int r = 0;
    struct vec v = { 1.5f, -2.0f, 0.25 };
    struct vec w = scale(v, 4);
    float a[5] = { 1, 2, 3, 4, 5 };

    set(&g[3], 7.5);
    float s = 0; for (int i = 0; i < 5; ++i) s += a[i];
    float *p = a + 4;
    if (*p - *(p - 3) == 3.0f) r |= 1;
    if (sizeof (struct vec) == 16) r |= 2;
    return r;
}
