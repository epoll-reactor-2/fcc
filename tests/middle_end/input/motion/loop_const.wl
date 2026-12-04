//fun main():
//       0:   int t0
//       1:   t0.0 = 111
//       2:   int t1
//       3:   t1.0 = 222
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//       7:   t3.0 = 0
//       8:   int t4
//      12:   int t5
//      13:   int t6
//      14:   t6.1 = 333 + 444
//      15:   t5.1 = t6.1
//      16:   int t7
//      17:   int t8
//      18:   t8.1 = t0.0 + t1.0
//      19:   t7.1 = t8.1
//      20:   int t9
//      21:   int t10
//      22:   t10.1 = t5.1 + t7.1
//      23:   t9.1 = t10.1
//            | t10.0 = φ(t10.undef, t10.1)
//            | t9.0 = φ(t9.undef, t9.1)
//            | t8.0 = φ(t8.undef, t8.1)
//            | t7.0 = φ(t7.undef, t7.1)
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.1 = φ(t3.0, t3.2)
//            | t2.1 = φ(t2.0, t2.2)
//       9:   | t4.1 = t3.1 < 333
//      10:   | if t4.1 != 0 goto L24
//      11:   | jmp L27
//      24:   | t2.2 = t2.1 + t9.1
//      25:   | t3.2 = t3.1 + 1
//      26:   | jmp L9
//      27:   int t11
//      28:   t11.0 = t2.1 & 1
//      29:   ret t11.0
int main() {
    int a = 111;
    int b = 222;
    int r = 0;
    for (int i = 0; i < 333; ++i) {
        int acc1 = 333 + 444;
        int acc2 = a + b;
        int acc3 = acc1 + acc2;
        r += acc3;
    }
    return r & 1;
}
