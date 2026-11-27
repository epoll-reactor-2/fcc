//fun main():
//       0:   int t0
//       1:   t0.0 = 3
//       2:   int t1
//       3:   t1.0 = 9
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//       7:   t3.0 = 0
//       8:   int t4
//      12:   int t5
//      13:   int t6
//      14:   t6.1 = t0.0 * t1.0
//      15:   t5.1 = t6.1
//      16:   int t7
//            | t7.0 = φ(t7.undef, t7.1)
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.1 = φ(t3.0, t3.2)
//            | t2.1 = φ(t2.0, t2.2)
//       9:   | t4.1 = t3.1 < 2
//      10:   | if t4.1 != 0 goto L17
//      11:   | jmp L21
//      17:   | t7.1 = t2.1 + t5.1
//      18:   | t2.2 = t7.1
//      19:   | t3.2 = t3.1 + 1
//      20:   | jmp L9
//      21:   ret t2.1
int main() {
    int a = 3;
    int b = 9;
    int s = 0;
    int i = 0;
    while (i < 2) {
        int t = a * b;
        s = s + t;
        ++i;
    }
    return s;
}
