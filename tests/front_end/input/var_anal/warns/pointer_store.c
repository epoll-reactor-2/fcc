//W<22:5>: Variable `arr` written, but never read
//W<27:5>: Variable `j` written, but never read
void f(long *q) {
    long *p = q;
    p[1] = 5;
}

void copy(char *dst, char *src, int n) {
    char *d = dst;
    char *s = src;
    while (n-- > 0)
        *(d++) = *(s++);
}

int counter(int base) {
    int i = 0;
    return base + i++;
}

int main() {
    long x = 1;
    long arr[4];
    long y = x;
    arr[0] = y;
    f(&x);
    copy(0, 0, 0);
    int j = 0;
    j++;
    counter(1);
    return 0;
}
