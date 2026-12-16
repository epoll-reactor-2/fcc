//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.0 = φ(t2.undef, t2.1)
//            | t1.1 = φ(t1.0, t1.2)
//            | t0.1 = φ(t0.0, t0.2)
//       4:   | int t2
//       5:   | t2.1 = t1.1 < 4
//       6:   | if t2.1 != 0 goto L8
//       7:   | jmp L19
//       8:   | int t3
//       9:   | t3.1 = 10
//      10:   | int t4
//      11:   | int t5
//      12:   | t5.1 = 15
//      13:   | t4.1 = 15
//      14:   | int t6
//      15:   | t6.1 = t0.1 + 15
//      16:   | t0.2 = t6.1
//      17:   | t1.2 = t1.1 + 1
//      18:   | jmp L4
//      19:   ret t0.1
int main() {
    int r = 0;
    for (int i = 0; i < 4; ++i) {
        int k = 10;
        int m = k + 5;
        r = r + m;
    }
    return r;
}
