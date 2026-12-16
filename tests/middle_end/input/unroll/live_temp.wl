//fun f(int t0):
//       0:   int t1
//       1:   t1.0 = 0
//       2:   int t2
//       3:   t2.0 = 0
//       4:   int t3
//       5:   t3.0 = 0
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.1 = φ(t3.0, t3.2)
//            | t2.1 = φ(t2.0, t2.2)
//            | t1.1 = φ(t1.0, t1.2)
//       6:   | int t4
//       7:   | t4.1 = t3.1 < t0
//       8:   | if t4.1 != 0 goto L10
//       9:   | jmp L16
//      10:   | int t5
//      11:   | t5.1 = t3.1 * 2
//      12:   | t1.2 = t5.1
//      13:   | t2.2 = t2.1 + 1
//      14:   | t3.2 = t3.1 + 1
//      15:   | jmp L6
//      16:   int t6
//      17:   t6.0 = t2.1 + t1.1
//      18:   ret t6.0
//fun main():
//       0:   int t0
//       1:   t0.0 = call f(5)
//       2:   ret t0.0
int f(int n) {
    int last = 0;
    int r = 0;
    for (int i = 0; i < n; ++i) {
        last = i * 2;
        r += 1;
    }
    return r + last;
}

int main() {
    return f(5);
}
