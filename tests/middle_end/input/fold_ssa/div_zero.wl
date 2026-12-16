//fun main(int t0):
//       0:   int t1
//       1:   t1.0 = 0
//       2:   int t2
//       3:   t2.0 = 7
//       4:   | int t3
//       5:   | t3.0 = t0 > 0
//       6:   | if t3.0 != 0 goto L8
//       7:   | jmp L11
//       8:   | int t4
//       9:   | t4.1 = 7 / 0
//      10:   | ret t4.1
//            t4.0 = φ(t4.undef, t4.undef)
//            t3.1 = φ(t3.0, t3.undef)
//            t2.1 = φ(t2.0, t2.undef)
//            t1.1 = φ(t1.0, t1.undef)
//      11:   int t5
//      12:   t5.0 = t2.1 % 3
//      13:   ret t5.0
int main(int a) {
    int z = 0;
    int k = 7;
    if (a > 0) {
        return k / z;
    }
    return k % 3;
}
