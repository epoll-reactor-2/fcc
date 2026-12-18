//fun f(int t0):
//       0:   int t1
//       1:   t1 = t0 + 1
//       2:   ret t1
//fun g(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   | int t2
//       3:   | t2 = t1 < 4
//       4:   | if t2 != 0 goto L6
//       5:   | jmp L13
//       6:   | | int t3
//       7:   | | t3 = t1 > 1
//       8:   | | if t3 != 0 goto L10
//       9:   | | jmp L11
//      10:   | | t0 = t0 + t1
//      11:   | t1 = t1 + 1
//      12:   | jmp L2
//      13:   ret t0
//fun main():
//       0:   int t0
//       1:   int t1
//       2:   t1 = call g(0)
//       3:   t0 = t1
//       4:   int t2
//       5:   t2 = 0
//       6:   | int t3
//       7:   | t3 = t2 < 4
//       8:   | if t3 != 0 goto L10
//       9:   | jmp L15
//      10:   | int t4
//      11:   | t4 = call f(t2)
//      12:   | t0 = t0 + t4
//      13:   | t2 = t2 + 1
//      14:   | jmp L6
//      15:   ret t0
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
