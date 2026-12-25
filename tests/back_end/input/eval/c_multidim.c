//63
/* Multi-dimensional arrays and pointers to arrays. */
static int sum(int (*m)[3], int rows) { int s = 0; for (int i = 0; i < rows; ++i) for (int j = 0; j < 3; ++j) s += m[i][j]; return s; }

int main(void) {
    int r = 0;
    int m[2][3] = { { 1, 2, 3 }, { 4, 5 } };
    int c[2][2][2] = { 1, 2, 3, 4, 5, 6, 7, 8 };
    int (*row)[3] = m;

    if (m[1][2] == 0 && m[1][1] == 5) r |= 1;
    if (sum(m, 2) == 15) r |= 2;
    if (row[1][0] == 4) r |= 4;
    if ((char *) (row + 1) - (char *) row == 12) r |= 8;
    if (c[1][0][1] == 6 && c[1][1][1] == 8) r |= 16;
    int *flat = &m[0][0];
    if (flat[4] == 5) r |= 32;
    return r;
}
