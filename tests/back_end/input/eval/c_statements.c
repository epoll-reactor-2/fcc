//5513346
int grade(int score) {
    if (score >= 90)
        return 4;
    else if (score >= 75)
        return 3;
    else if (score >= 50)
        return 2;
    else
        return 1;
}

int pairs(int n) {
    int c = 0;
    int i;
    int j;
    for (i = 0, j = n; i < j; ++i, --j)
        c = c + 1;
    return c;
}

int digits(int n) {
    int d = 0;
    do
        ++d;
    while ((n = n / 10) > 0);
    return d;
}

int main() {
    int total = 0;
    int k = 0;
    while (k < 3)
        total += ++k;
    for (int i = 0; i < 4; ++i)
        ;
    {
        int scoped = 1000;
        total = total + scoped;
    }
    return total + grade(95) * 10 + grade(80) * 100 + grade(60) * 1000 + grade(10) * 10000
         + pairs(9) * 100000 + digits(12345) * 1000000;
}
