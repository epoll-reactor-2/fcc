//15
/* Pointers to floating point values loaded from arrays and through
   other pointers. */
static float rows[2][4] = { { 1, 2, 3, 4 }, { 5, 6, 7, 8 } };

int main() {
    int r = 0;
    float v = 2.5f;
    double d = 4.5;
    float *a[2];
    double *b[2] = { &d, &d };
    float *p = &v;
    float **pp = &p;
    float (*list[2])[4] = { rows, rows + 1 };

    a[0] = p;
    a[1] = *pp;
    float *q = a[1];
    if (a[0] == p && q == p && *q == 2.5f) r = r | 1;
    if (b[1] == &d && *b[1] == 4.5) r = r | 2;
    if (list[0] == rows && list[1][0][2] == 7.0f) r = r | 4;
    *a[0] = 3.5f;
    if (v == 3.5f && **pp == 3.5f) r = r | 8;
    return r;
}
