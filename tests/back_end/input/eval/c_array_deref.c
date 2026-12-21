//1224
/* `*array` is the first element of array. */
int main(void) {
    char s[4] = "abc";
    int a[3] = { 1, 2, 3 };
    int m[2][2] = { { 10, 20 }, { 30, 40 } };
    *a = 4;
    int r = 0;
    if (*s == 'a') r += 1000;
    r += *a * 50;
    r += (*m)[1];
    r += **m - 6;
    return r;
}
