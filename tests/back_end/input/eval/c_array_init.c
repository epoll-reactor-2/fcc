//1510181
int sum(int *p, int n) {
    int s = 0;
    for (int i = 0; i < n; ++i)
        s += p[i];
    return s;
}

int main() {
    int small[5] = { 1, 2, 3 };
    int big[40] = { 7 };
    int sized[] = { 10, 20, 30, 40, };
    char str[] = "hello";
    char buf[8] = "hi";
    int len = 0;
    while (str[len] != '\0')
        ++len;
    int buf_zero = buf[2] == 0 && buf[7] == 0;
    return sum(&small[0], 5) + sum(&big[0], 40) * 10 + sum(&sized[0], 4) * 100
         + len * 100000 + buf_zero * 1000000 + buf[1];
}
