//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.0 = φ(t2.undef, t2.1)
//            | t1.1 = φ(t1.0, t1.2)
//            | t0.1 = φ(t0.0, t0.2)
//       4:   | int t2
//       5:   | t2.1 = t1.1 < 10
//       6:   | if t2.1 != 0 goto L8
//       7:   | jmp L15
//       8:   | int t3
//       9:   | t3.1 = t0.1 + t1.1
//      10:   | t0.2 = t3.1
//      11:   | int t4
//      12:   | t4.1 = t1.1 + 1
//      13:   | t1.2 = t4.1
//      14:   | jmp L4
//      15:   ret t0.1
int main() {
    int s = 0;
    int i = 0;
    while (i < 10) {
        s = s + i;
        i = i + 1;
    }
    return s;
}
