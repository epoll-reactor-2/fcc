//fun f(int t0):
//       0:   int t1
//       1:   t1 = t0 + 1
//       2:   ret t1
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
//       1:   int t1
//       2:   t1 = call g(0)
//       3:   t0 = t1
//       4:   int t2
//       5:   t2 = 0
//       6:   | if t2 < 4 goto L8
//       7:   | jmp L13
//       8:   | int t3
//       9:   | t3 = call f(t2)
//      10:   | t0 = t0 + t3
//      11:   | t2 = t2 + 1
//      12:   | jmp L6
//      13:   ret t0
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
