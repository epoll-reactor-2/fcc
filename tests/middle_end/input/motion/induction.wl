//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//       4:   int t2
//       8:   int t3
//       9:   int t4
//      12:   int t5
//      13:   int t6
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.0 = φ(t2.undef, t2.1)
//            | t1.1 = φ(t1.0, t1.2)
//            | t0.1 = φ(t0.0, t0.2)
//       5:   | t2.1 = t1.1 < 100
//       6:   | if t2.1 != 0 goto L10
//       7:   | jmp L19
//      10:   | t4.1 = t1.1 * 2
//      11:   | t3.1 = t4.1
//      14:   | t6.1 = t3.1 + 10
//      15:   | t5.1 = t6.1
//      16:   | t0.2 = t0.1 + t5.1
//      17:   | t1.2 = t1.1 + 1
//      18:   | jmp L5
//      19:   ret t0.1
int main() {
    int result = 0;

    for (int i = 0; i < 100; ++i) {
        int x = i * 2;
        int y = x + 10;
        result += y;
    }

    return result;
}
