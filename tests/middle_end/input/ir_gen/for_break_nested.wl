//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   | int t3
//       7:   | t3 = t2 < 8
//       8:   | if t3 != 0 goto L10
//       9:   | jmp L35
//      10:   | | int t4
//      11:   | | t4 = t2 == 2
//      12:   | | if t4 != 0 goto L14
//      13:   | | jmp L16
//      14:   | | t1 = 100
//      15:   | | jmp L35
//      16:   | int t5
//      17:   | t5 = 0
//      18:   | | int t6
//      19:   | | t6 = t5 < 3
//      20:   | | if t6 != 0 goto L22
//      21:   | | jmp L32
//      22:   | | | int t7
//      23:   | | | t7 = t5 == 1
//      24:   | | | if t7 != 0 goto L26
//      25:   | | | jmp L27
//      26:   | | | jmp L32
//      27:   | | int t8
//      28:   | | t8 = t0 + 1
//      29:   | | t0 = t8
//      30:   | | t5 = t5 + 1
//      31:   | | jmp L18
//      32:   | t1 = t2
//      33:   | t2 = t2 + 1
//      34:   | jmp L6
//      35:   int t9
//      36:   int t10
//      37:   t10 = t0 * 1000
//      38:   t9 = t10 + t1
//      39:   ret t9
int main() {
    int s = 0;
    int t = 0;

    for (int i = 0; i < 8; ++i) {
        if (i == 2) {
            t = 100;
            break;
        }
        for (int j = 0; j < 3; ++j) {
            if (j == 1) {
                break;
            }
            s = s + 1;
        }
        t = i;
    }

    return s * 1000 + t;
}
