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
//      14:   int t11
//      15:   int t12
//      16:   int t13
//      17:   | t3 = t2 < 3
//      18:   | if t3 != 0 goto L20
//      19:   | jmp L41
//      20:   | t4 = 0
//      21:   | t9 = t0 + t2
//      22:   | t8 = t9
//      23:   | | t5 = t4 < 4
//      24:   | | if t5 != 0 goto L26
//      25:   | | jmp L39
//      26:   | | t6 = 0
//      27:   | | t11 = t8 * t4
//      28:   | | t10 = t11
//      29:   | | | t7 = t6 < 5
//      30:   | | | if t7 != 0 goto L32
//      31:   | | | jmp L37
//      32:   | | | t13 = t10 + t6
//      33:   | | | t12 = t13
//      34:   | | | t1 = t1 + t12
//      35:   | | | t6 = t6 + 1
//      36:   | | | jmp L29
//      37:   | | t4 = t4 + 1
//      38:   | | jmp L23
//      39:   | t2 = t2 + 1
//      40:   | jmp L17
//      41:   ret t1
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
