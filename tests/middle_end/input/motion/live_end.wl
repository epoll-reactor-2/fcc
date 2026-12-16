//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 100
//       4:   int t2
//       5:   t2.0 = 10
//       6:   int t3
//       7:   t3.0 = 20
//       8:   int t4
//      12:   int t5
//      13:   t5.1 = t2.0 * t3.0
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t1.1 = φ(t1.0, t1.2)
//            | t0.1 = φ(t0.0, t0.2)
//       9:   | t4.1 = t0.1 < 0
//      10:   | if t4.1 != 0 goto L14
//      11:   | jmp L17
//      14:   | t1.2 = t5.1
//      15:   | t0.2 = t0.1 + 1
//      16:   | jmp L9
//      17:   ret t1.1
int main() {
    int i = 0;
    int t = 100;
    int a = 10;
    int b = 20;

    while (i < 0) {
        t = a * b;
        i++;
    }

    return t;
}
