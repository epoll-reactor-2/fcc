//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   | if t2 < 8 goto L8
//       7:   | jmp L27
//       8:   | | if t2 == 2 goto L10
//       9:   | | jmp L12
//      10:   | | t1 = 100
//      11:   | | jmp L27
//      12:   | int t3
//      13:   | t3 = 0
//      14:   | | if t3 < 3 goto L16
//      15:   | | jmp L24
//      16:   | | | if t3 == 1 goto L18
//      17:   | | | jmp L19
//      18:   | | | jmp L24
//      19:   | | int t4
//      20:   | | t4 = t0 + 1
//      21:   | | t0 = t4
//      22:   | | t3 = t3 + 1
//      23:   | | jmp L14
//      24:   | t1 = t2
//      25:   | t2 = t2 + 1
//      26:   | jmp L6
//      27:   int t5
//      28:   int t6
//      29:   t6 = t0 * 1000
//      30:   t5 = t6 + t1
//      31:   ret t5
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
