//fun main():
//       0:   int t0
//       1:   t0.0 = 1
//       2:   int t1
//       3:   t1.0 = 1
//       4:   int t2
//       5:   t2.0 = 0
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.1 = φ(t2.0, t2.2)
//            | t1.1 = φ(t1.0, t1.2)
//            | t0.1 = φ(t0.0, t0.2)
//       6:   | int t3
//       7:   | t3.1 = t2.1 < 100
//       8:   | if t3.1 != 0 goto L10
//       9:   | jmp L18
//      10:   | int t4
//      11:   | int t5
//      12:   | t5.1 = t0.1 + t1.1
//      13:   | t4.1 = t5.1
//      14:   | t0.2 = t1.1
//      15:   | t1.2 = t4.1
//      16:   | t2.2 = t2.1 + 1
//      17:   | jmp L6
//      18:   ret t1.1
int main() {
    int a = 1;
    int b = 1;
    for (int i = 0; i < 100; ++i) {
        int c = a + b;
        a = b;
        b = c;
    }
    return b;
}
