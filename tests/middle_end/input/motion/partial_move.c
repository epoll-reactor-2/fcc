//fun main():
//       0:   int t0
//       1:   t0 = 5
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   int t4
//       8:   int t5
//       9:   int t6
//      10:   int t7
//      11:   int t8
//      12:   int t9
//      13:   int t10
//      14:   | if t2 < 3 goto L16
//      15:   | jmp L35
//      16:   | t3 = 0
//      17:   | t6 = t0 + t2
//      18:   | t5 = t6
//      19:   | | if t3 < 4 goto L21
//      20:   | | jmp L33
//      21:   | | t4 = 0
//      22:   | | t8 = t5 * t3
//      23:   | | t7 = t8
//      24:   | | | if t4 < 5 goto L26
//      25:   | | | jmp L31
//      26:   | | | t10 = t7 + t4
//      27:   | | | t9 = t10
//      28:   | | | t1 = t1 + t9
//      29:   | | | t4 = t4 + 1
//      30:   | | | jmp L24
//      31:   | | t3 = t3 + 1
//      32:   | | jmp L19
//      33:   | t2 = t2 + 1
//      34:   | jmp L14
//      35:   ret t1
int main() {
    int a = 5;
    int result = 0;

    for (int i = 0; i < 3; ++i) {
        // int t = a + i;
        // ~> t9.3 = t0.0 + t2.1
        for (int j = 0; j < 4; ++j) {
            // int s = t * j;
            // ~> t11.3 = t8.3 * t4.2
            for (int k = 0; k < 5; ++k) {
                int t = a + i;
                int s = t * j;
                int r = s + k;
                result += r;
            }
        }
    }

    return result;
}
