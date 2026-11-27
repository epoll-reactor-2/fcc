//fun main():
//       0:   int t0
//       1:   t0.0 = 3
//       2:   int t1
//       3:   t1.0 = 4
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//       7:   t3.0 = 0
//       8:   int t4
//       9:   t4.0 = 0
//      10:   int t5
//      14:   int t6
//      15:   t6.1 = t0.0 * t1.0
//      16:   t2.2 = t6.1
//      17:   int t7
//            | t7.0 = φ(t7.undef, t7.1)
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.1 = φ(t4.0, t4.2)
//            | t3.1 = φ(t3.0, t3.2)
//            | t2.1 = φ(t2.0, t2.2)
//      11:   | t5.1 = t4.1 < 10
//      12:   | if t5.1 != 0 goto L18
//      13:   | jmp L22
//      18:   | t7.1 = t3.1 + t2.2
//      19:   | t3.2 = t7.1
//      20:   | t4.2 = t4.1 + 1
//      21:   | jmp L11
//      22:   ret t3.1
int main() {
    int a = 3;
    int b = 4;
    int t = 0;
    int s = 0;
    int i = 0;
    while (i < 10) {
        t = a * b;
        s = s + t;
        ++i;
    }
    return s;
}
