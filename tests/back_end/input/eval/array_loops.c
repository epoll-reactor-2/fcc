//8291
int f(int x) {
    int mem[3];
    mem[0] = 1; mem[1] = 2; mem[2] = 3;
    if (x) { mem[1] = 100; }
    int s = 0;
    for (int i = 0; i < 3; ++i) { s += mem[i]; }
    return s;
}

int g(int x) {
    int mem[3];
    int s = 0;
    int i = 0;
    mem[0] = 1; mem[1] = 2; mem[2] = 3;
    if (x) { mem[1] = 100; }
    for (; i < 3; ++i) { s += mem[i]; }
    return s;
}

int h(int x) {
    int mem[3];
    int s = 0;
    int i = 0;
    mem[0] = 1; mem[1] = 2; mem[2] = 3;
    if (x) { mem[1] = 100; } else { mem[2] = 50; }
    while (i < 3) { s += mem[i]; ++i; }
    return s;
}

int main() {
    return f(1) + f(0) * 1000 + g(1) * 3 + g(0) * 7 + h(1) * 11 + h(0) * 13;
}
