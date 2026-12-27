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
//      11:   | if t2 < 3 goto L13
//      12:   | jmp L29
//      13:   | t3 = 0
//      14:   | t5 = t0 + t2
//      15:   | | if t3 < 4 goto L17
//      16:   | | jmp L27
//      17:   | | t4 = 0
//      18:   | | t6 = t5 * t3
//      19:   | | | if t4 < 5 goto L21
//      20:   | | | jmp L25
//      21:   | | | t7 = t6 + t4
//      22:   | | | t1 = t1 + t7
//      23:   | | | t4 = t4 + 1
//      24:   | | | jmp L19
//      25:   | | t3 = t3 + 1
//      26:   | | jmp L15
//      27:   | t2 = t2 + 1
//      28:   | jmp L11
//      29:   ret t1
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
