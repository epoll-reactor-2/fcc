//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | int t2
//       5:   | t2 = t0 < 6
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L42
//       8:   | t0 = t0 + 1
//       9:   | | int t3
//      10:   | | t3 = t0 == 3
//      11:   | | if t3 != 0 goto L13
//      12:   | | jmp L14
//      13:   | | jmp L4
//      14:   | int t4
//      15:   | t4 = 0
//      16:   | | t4 = t4 + 1
//      17:   | | | int t5
//      18:   | | | t5 = t4 == 2
//      19:   | | | if t5 != 0 goto L21
//      20:   | | | jmp L22
//      21:   | | | jmp L30
//      22:   | | | int t6
//      23:   | | | t6 = t4 == 4
//      24:   | | | if t6 != 0 goto L26
//      25:   | | | jmp L27
//      26:   | | | jmp L33
//      27:   | | int t7
//      28:   | | t7 = t1 + t4
//      29:   | | t1 = t7
//      30:   | | int t8
//      31:   | | t8 = t4 < 9
//      32:   | | if t8 != 0 goto L16
//      33:   | | int t9
//      34:   | | t9 = t0 == 5
//      35:   | | if t9 != 0 goto L37
//      36:   | | jmp L38
//      37:   | | jmp L42
//      38:   | int t10
//      39:   | t10 = t1 + 100
//      40:   | t1 = t10
//      41:   | jmp L4
//      42:   ret t1
int main() {
    int i = 0;
    int s = 0;

    while (i < 6) {
        ++i;
        if (i == 3) {
            continue;
        }
        int j = 0;
        do {
            ++j;
            if (j == 2) {
                continue;
            }
            if (j == 4) {
                break;
            }
            s = s + j;
        } while (j < 9);
        if (i == 5) {
            break;
        }
        s = s + 100;
    }

    return s;
}
