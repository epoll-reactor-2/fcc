//fun main():
//       0:   int t0
//       1:   t0.0 = 2
//       2:   int t1
//       3:   int t2
//       4:   t2.0 = 3
//       5:   t1.0 = 3
//       6:   | int t3
//       7:   | t3.0 = 0
//       8:   | if t3.0 != 0 goto L10
//       9:   | jmp L11
//      10:   | t0.1 = 50
//            t0.2 = φ(t0.0, t0.1)
//      11:   int t4
//      12:   int t5
//      13:   t5.0 = t0.2 * 6
//      14:   t4.0 = t5.0
//      15:   ret t4.0
int main() {
    int a = 2;
    int b = a + 1;
    if (b > 100) {
        a = 50;
    }
    int c = a * 6;
    return c;
}
