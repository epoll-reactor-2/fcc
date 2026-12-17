//fun f(int t0):
//       0:   int t1
//       1:   t1.0 = 0
//       2:   int t2
//       3:   t2.0 = 0
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.1 = φ(t2.0, t2.2)
//            | t1.1 = φ(t1.0, t1.3)
//       4:   | int t3
//       5:   | t3.1 = t2.1 < t0
//       6:   | if t3.1 != 0 goto L8
//       7:   | jmp L15
//       8:   | | int t4
//       9:   | | t4.1 = t1.1 < 100
//      10:   | | if t4.1 != 0 goto L12
//      11:   | | jmp L13
//      12:   | | t1.2 = t1.1 + t2.1
//            | t1.3 = φ(t1.1, t1.2)
//      13:   | t2.2 = t2.1 + 1
//      14:   | jmp L4
//      15:   ret t1.1
//fun main():
//       0:   int t0
//       1:   t0.0 = call f(10)
//       2:   ret t0.0
int f(int n) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        if (r < 100) {
            r += i;
        }
    }
    return r;
}

int main() {
    return f(10);
}
