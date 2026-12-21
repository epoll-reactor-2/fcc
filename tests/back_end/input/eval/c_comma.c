//209
/* Comma operator in value context. */
int main() {
    int a = 1, k = 0, v = 0;
    int b = (a, a + 1);
    int n = 0;
    for (int i = 0; i < 3 && (k = i, v = i * 2, 1); ++i)
        n += k + v;
    return b * 100 + n;
}
