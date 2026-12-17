//fun main():
//       0:   int t0
//       1:   t0.0 = 10
//       2:   int t1
//       3:   t1.0 = 0
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//      10:   int t4
//      11:   int t5
//            | t8.0 = φ(t8.undef, t8.2)
//            | t7.0 = φ(t7.undef, t7.2)
//            | t6.0 = φ(t6.undef, t6.2)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.1 = φ(t2.0, t2.4)
//            | t1.1 = φ(t1.0, t1.3)
//       7:   | t3.1 = t2.1 < 100
//       8:   | if t3.1 != 0 goto L12
//       9:   | jmp L27
//      12:   | | t5.1 = t2.1 % 2
//      13:   | | t4.1 = t5.1 == 0
//      14:   | | if t4.1 != 0 goto L16
//      15:   | | jmp L18
//      16:   | | t2.2 = t2.1 + 1
//      17:   | | jmp L25
//      18:   | int t6
//      19:   | int t7
//      20:   | t7.1 = t0.0 * 5
//      21:   | t6.1 = t7.1
//      22:   | int t8
//      23:   | t8.1 = t1.1 + t6.1
//      24:   | t1.2 = t8.1
//            | t8.2 = φ(t8.0, t8.1)
//            | t7.2 = φ(t7.0, t7.1)
//            | t6.2 = φ(t6.0, t6.1)
//            | t2.3 = φ(t2.2, t2.1)
//            | t1.3 = φ(t1.1, t1.2)
//      25:   | t2.4 = t2.3 + 1
//      26:   | jmp L7
//      27:   ret t1.1
int main() {
    int a = 10;
    int result = 0;

    for (int i = 0; i < 100; ++i) {
        if (i % 2 == 0) {
            ++i;
            continue;
        }

        int x = a * 5;
        result = result + x;
    }

    return result;
}
