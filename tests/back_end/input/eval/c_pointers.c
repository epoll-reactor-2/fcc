//246713158
/* Pointer parameters, subscripts of pointers, assignments
   and increments through pointers, values of assignments
   and increments. */
float sum(float *v, int n) {
    float s = 0.0;
    for (int i = 0; i < n; ++i)
        s += v[i];
    return s;
}

void fill(int *p, int n) {
    for (int i = 0; i < n; ++i)
        p[i] = i * i;
}

int main() {
    float v[4] = { 1.0, 2.0, 3.0, 6.0 };
    int sq[6];
    fill(&sq[0], 6);

    int counts[4] = { 0 };
    for (int i = 0; i < 10; ++i)
        counts[i % 4]++;

    int n = 5;
    int *p = &n;
    (*p)++;
    ++*p;
    *p += 10;

    int k = 3;
    int old = k++;
    int a;
    int b;
    a = b = 4;

    int arr[3];
    int j = 0;
    arr[j++] = 7;
    arr[j++] = 8;
    arr[j] = 9;
    arr[1] -= 3;

    int r = sq[5] + sq[3] * 100 + (sum(&v[0], 4) == 12.0) * 10000;
    r = r + counts[0] + counts[1] * 10 + counts[2] * 100 + counts[3] * 1000;
    return r + n * 100000 + (old + k + a + b) * 1000000 + (arr[0] + arr[1] + arr[2] + j) * 10000000;
}
