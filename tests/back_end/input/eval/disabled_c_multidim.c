//3
/* Multi-dimensional arrays and pointers to arrays. Checks fcc currently fails. */
static int sum(int (*m)[3], int rows) { int s = 0; for (int i = 0; i < rows; ++i) for (int j = 0; j < 3; ++j) s += m[i][j]; return s; }

int main(void) {
    int r = 0;
    int m[2][3] = { { 1, 2, 3 }, { 4, 5 } };
    int c[2][2][2] = { 1, 2, 3, 4, 5, 6, 7, 8 };
    int (*row)[3] = m;

    if (sizeof m == 24 && sizeof m[0] == 12) r |= 1;
    if (*(*(m + 1) + 0) == 4) r |= 2;
    int *flat = &m[0][0];
    return r;
}
