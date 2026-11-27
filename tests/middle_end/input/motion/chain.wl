//fun main():
//       0:   int t0
//       1:   t0.0 = 2
//       2:   int t1
//       3:   t1.0 = 3
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//       7:   t3.0 = 0
//       8:   int t4
//       9:   t4.0 = 0
//      10:   int t5
//      11:   t5.0 = 0
//      12:   int t6
//      16:   int t7
//      17:   t7.1 = t0.0 + t1.0
//      18:   t2.2 = t7.1
//      19:   int t8
//      20:   t8.1 = t2.2 * t0.0
//      21:   t3.2 = t8.1
//      22:   int t9
//            | t9.0 = φ(t9.undef, t9.1)
//            | t8.0 = φ(t8.undef, t8.1)
//            | t7.0 = φ(t7.undef, t7.1)
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.1 = φ(t5.0, t5.2)
//            | t4.1 = φ(t4.0, t4.2)
//            | t3.1 = φ(t3.0, t3.2)
//            | t2.1 = φ(t2.0, t2.2)
//      13:   | t6.1 = t5.1 < 4
//      14:   | if t6.1 != 0 goto L23
//      15:   | jmp L27
//      23:   | t9.1 = t4.1 + t3.2
//      24:   | t4.2 = t9.1
//      25:   | t5.2 = t5.1 + 1
//      26:   | jmp L13
//      27:   ret t4.1
int main() {
    int a = 2;
    int b = 3;
    int x = 0;
    int y = 0;
    int s = 0;
    int i = 0;
    while (i < 4) {
        x = a + b;
        y = x * a;
        s = s + y;
        ++i;
    }
    return s;
}
