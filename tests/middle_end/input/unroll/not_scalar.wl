//fun f(int t0):
//       0:   int t1
//       1:   t1.0 = t0 + 1
//       2:   ret t1.0
//fun g(int t0):
//       0:   int t1
//       1:   t1.0 = 0
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.0 = φ(t2.undef, t2.1)
//            | t1.1 = φ(t1.0, t1.2)
//            | t0.0 = φ(t0.undef, t0.2)
//       2:   | int t2
//       3:   | t2.1 = t1.1 < 4
//       4:   | if t2.1 != 0 goto L6
//       5:   | jmp L13
//       6:   | | int t3
//       7:   | | t3.1 = t1.1 > 1
//       8:   | | if t3.1 != 0 goto L10
//       9:   | | jmp L11
//      10:   | | t0.1 = t0.0 + t1.1
//            | t0.2 = φ(t0.0, t0.1)
//      11:   | t1.2 = t1.1 + 1
//      12:   | jmp L2
//      13:   ret t0.0
//fun main():
//       0:   int t0
//       1:   int t1
//       2:   t1.0 = call g(0)
//       3:   t0.0 = t1.0
//       4:   int t2
//       5:   t2.0 = 0
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.1 = φ(t2.0, t2.2)
//            | t0.1 = φ(t0.0, t0.2)
//       6:   | int t3
//       7:   | t3.1 = t2.1 < 4
//       8:   | if t3.1 != 0 goto L10
//       9:   | jmp L15
//      10:   | int t4
//      11:   | t4.1 = call f(t2.1)
//      12:   | t0.2 = t0.1 + t4.1
//      13:   | t2.2 = t2.1 + 1
//      14:   | jmp L6
//      15:   ret t0.1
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
