//1177
int max(int a, int b) {
    return a > b ? a : b;
}

int sign(int x) {
    return x > 0 ? 1 : x < 0 ? -1 : 0;
}

int count_odd(int n) {
    int c = 0;
    for (int i = 0; i < n; ++i)
        c += i % 2 == 1 ? 1 : 0;
    return c;
}

float pick(int which, float a, float b) {
    return which ? a : b;
}

int main() {
    int x = 7;
    int y = x > 5 ? max(x, 3) * 2 : max(x, 30);
    char c = x == 7 ? 'y' : 'n';
    float f = pick(1, 2.5, 4.0) + pick(0, 2.5, 4.0);
    return y + sign(-12) + sign(0) * 2 + sign(5) * 3 + count_odd(9) * 10 + c + (f > 6.0 ? 1000 : 2000);
}
