//fun f(int t0):
//       0:   ret t0 + 1
//fun g(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   | if t1 < 4 goto L4
//       3:   | jmp L9
//       4:   | | if t1 > 1 goto L6
//       5:   | | jmp L7
//       6:   | | t0 = t0 + t1
//       7:   | t1 = t1 + 1
//       8:   | jmp L2
//       9:   ret t0
//fun main():
//       0:   int t0
//       1:   t0 = call g(0)
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 4 goto L6
//       5:   | jmp L11
//       6:   | int t2
//       7:   | t2 = call f(t1)
//       8:   | t0 = t0 + t2
//       9:   | t1 = t1 + 1
//      10:   | jmp L4
//      11:   ret t0
int f(int x) {
    return x + 1;
}

int g(int r) {
    for (int i = 0; i < 4; ++i) {
        if (i > 1) {
            r += i;
        }
    }
    return r;
}

int main() {
    int r = g(0);
    for (int j = 0; j < 4; ++j) {
        r += f(j);
    }
    return r;
}
