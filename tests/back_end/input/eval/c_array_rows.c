//511
/* Rows of multidimensional arrays: sizes and pointer arithmetic. */
struct s { int m[3][4]; char c[5]; };
int g[3][4];
int g3[2][3][4];
char *names[2][3];
struct s sa[2][3];
short h[7];

int main() {
    int r = 0;
    int i = 1;
    int l[3][4];
    struct s v;
    for (int k = 0; k < 12; ++k) { g[k / 4][k % 4] = k; l[k / 4][k % 4] = k; }
    for (int k = 0; k < 24; ++k) g3[k / 12][k / 4 % 3][k % 4] = k;

    if (sizeof (g[0]) == 16 && sizeof g[i] == 16 && sizeof *g == 16 && sizeof *l == 16 && sizeof *(g + 1) == 16) r = r | 1;
    if (sizeof g3[1] == 48 && sizeof g3[1][2] == 16 && sizeof *g3[1] == 16 && sizeof **g3 == 16) r = r | 2;
    if (sizeof names[1] == 24 && sizeof v.m[1] == 16 && sizeof sa[1] == 168 && sizeof sa[1][2].m[0] == 16) r = r | 4;
    if (sizeof &g[0] == 8 && sizeof &g == 8 && sizeof *&g == 48 && sizeof *&h == 14 && sizeof (g[0] + 1) == 8) r = r | 8;
    if (sizeof ((int *) g[0]) == 8 && sizeof ((char *) sa) == 8 && sizeof &sa == 8) r = r | 16;
    if ((*(g + 1))[2] == 6 && *(*(l + i) + 3) == 7 && (**(g3 + 1))[1] == 13) r = r | 32;
    if (*g3[1][2] == 20 && **g3[1] == 12 && *(*(g3[1] + 1) + 2) == 18 && (g3[1] + 2)[0][1] == 21) r = r | 64;
    if ((char *) (&g + 1) - (char *) g == 48 && (char *) (&g[0] + 1) - (char *) g == 16 && (char *) (&h + 1) - (char *) h == 14) r = r | 128;
    int (*row)[4] = g3[1];
    if (row[1][1] == 17 && sizeof _Generic(g[0], int *: h, default: g) == 14) r = r | 256;
    return r;
}
