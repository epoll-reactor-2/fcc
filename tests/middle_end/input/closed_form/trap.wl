//fun f(int t0, int t1):
//       0:   int t2
//       1:   t2.0 = 0
//       2:   int t3
//       3:   t3.0 = 0
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.1 = φ(t3.0, t3.2)
//            | t2.1 = φ(t2.0, t2.2)
//       4:   | int t4
//       5:   | t4.1 = t3.1 < t0
//       6:   | if t4.1 != 0 goto L8
//       7:   | jmp L15
//       8:   | int t5
//       9:   | int t6
//      10:   | t6.1 = t3.1 / t1
//      11:   | t5.1 = t6.1
//      12:   | t2.2 = t2.1 + 1
//      13:   | t3.2 = t3.1 + 1
//      14:   | jmp L4
//      15:   ret t2.1
//fun main():
//       0:   int t0
//       1:   t0.0 = call f(10, 1)
//       2:   ret t0.0
int f(int n, int d) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        int t = i / d;
        r += 1;
    }
    return r;
}

int main() {
    return f(10, 1);
}
