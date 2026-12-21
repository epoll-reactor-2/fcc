//113102
int neg(int x) {
    return -x;
}

int main() {
    int a = 5;
    int b = -a;
    int c = -(a + b * 2);
    int d = !a + !0 * 10 + !!a * 100;
    int e = ~a;
    int f = ~(~a);
    float g = 1.5;
    float h = -g;
    char ch = 3;
    int i = -ch + ~ch;
    int r = b + c + d + e + f + neg(-3) * 1000 + i;
    if (h < -1.0)
        r = r + 10000;
    if (!(a > 10))
        r = r + 100000;
    return r;
}
