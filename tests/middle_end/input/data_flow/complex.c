//fun __do():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 1
//       4:   int t2
//       5:   t2 = 2
//       6:   int t3
//       7:   t3 = 3
//       8:   int t4
//       9:   t4 = 0
//      10:   | int t5
//      11:   | t5 = t0 + t1
//      12:   | int t6
//      13:   | t6 = t2 * t3
//      14:   | int t7
//      15:   | t7 = t5 << t6
//      16:   | if t4 < t7 goto L18
//      17:   | jmp L35
//      18:   | | if t0 != 0 goto L20
//      19:   | | jmp L33
//      20:   | | | if t1 != 0 goto L22
//      21:   | | | jmp L18
//      22:   | | | | if t2 != 0 goto L24
//      23:   | | | | jmp L30
//      24:   | | | | | if t3 != 0 goto L26
//      25:   | | | | | jmp L28
//      26:   | | | | | t4 = t4 - 1
//      27:   | | | | | jmp L22
//      28:   | | | | | t4 = t4 + 1
//      29:   | | | | jmp L22
//      30:   | | | t2 = t2 % 13
//      31:   | | | jmp L20
//      32:   | | jmp L18
//      33:   | t4 = t4 + 1
//      34:   | jmp L10
//      35:   int t8
//      36:   t8 = t0 + t1
//      37:   ret t8 + t3
//fun __dont():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 1
//       4:   int t2
//       5:   t2 = 2
//       6:   int t3
//       7:   t3 = 3
//       8:   int t4
//       9:   t4 = 0
//      10:   | int t5
//      11:   | t5 = t0 + t1
//      12:   | int t6
//      13:   | t6 = t2 * t3
//      14:   | int t7
//      15:   | t7 = t5 << t6
//      16:   | if t4 < t7 goto L18
//      17:   | jmp L35
//      18:   | | if t0 != 0 goto L20
//      19:   | | jmp L33
//      20:   | | | if t1 != 0 goto L22
//      21:   | | | jmp L18
//      22:   | | | | if t2 != 0 goto L24
//      23:   | | | | jmp L30
//      24:   | | | | | if t3 != 0 goto L26
//      25:   | | | | | jmp L28
//      26:   | | | | | t4 = t4 - 1
//      27:   | | | | | jmp L22
//      28:   | | | | | t4 = t4 + 1
//      29:   | | | | jmp L22
//      30:   | | | t0 = t0 % 13
//      31:   | | | jmp L20
//      32:   | | jmp L18
//      33:   | t4 = t4 + 1
//      34:   | jmp L10
//      35:   ret t0
//fun main():
//       0:   ret 0
int __do() {
    int a = 0;
    int b = 1;
    int c = 2;
    int d = 3;

    for (int i = 0; i < a + b << c * d; ++i) {
        while (a) {
            while (b) {
                while (c) {
                    if (d) {
                        --i;
                    } else {
                        ++i;
                    }
                }
                c = c % 13;
            }
        }
    }

    return a + b + d;
}

int __dont() {
    int a = 0;
    int b = 1;
    int c = 2;
    int d = 3;

    for (int i = 0; i < a + b << c * d; ++i) {
        while (a) {
            while (b) {
                while (c) {
                    if (d) {
                        --i;
                    } else {
                        ++i;
                    }
                }
                a = a % 13;
            }
        }
    }

    return a;
}

int main() {
    return 0;
}
