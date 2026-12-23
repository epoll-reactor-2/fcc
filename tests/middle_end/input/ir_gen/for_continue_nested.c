//fun in_out():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = t0
//       4:   int t2
//       5:   t2 = t1
//       6:   int t3
//       7:   t3 = 0
//       8:   | int t4
//       9:   | int t5
//      10:   | int t6
//      11:   | t6 = t0 + t1
//      12:   | t5 = t6 + t2
//      13:   | t4 = t3 < t5
//      14:   | if t4 != 0 goto L16
//      15:   | jmp L40
//      16:   | t0 = t0 + 1
//      17:   | t1 = t1 + 1
//      18:   | t2 = t2 + 1
//      19:   | | int t7
//      20:   | | int t8
//      21:   | | t8 = t3 % 2
//      22:   | | t7 = t8 == 0
//      23:   | | if t7 != 0 goto L25
//      24:   | | jmp L27
//      25:   | | t3 = t3 + 1
//      26:   | | jmp L35
//      27:   | | int t9
//      28:   | | t9 = 0
//      29:   | | | if t9 < 100 goto L31
//      30:   | | | jmp L34
//      31:   | | | jmp L32
//      32:   | | | t3 = t3 + 1
//      33:   | | | jmp L29
//      34:   | | jmp L38
//      35:   | t0 = t0 - 1
//      36:   | t1 = t1 - 1
//      37:   | t2 = t2 - 1
//      38:   | t3 = t3 + 1
//      39:   | jmp L8
//      40:   ret
//fun out_in():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = t0
//       4:   int t2
//       5:   t2 = t1
//       6:   int t3
//       7:   t3 = 0
//       8:   | int t4
//       9:   | int t5
//      10:   | int t6
//      11:   | t6 = t0 + t1
//      12:   | t5 = t6 + t2
//      13:   | t4 = t3 < t5
//      14:   | if t4 != 0 goto L16
//      15:   | jmp L40
//      16:   | t0 = t0 + 1
//      17:   | t1 = t1 + 1
//      18:   | t2 = t2 + 1
//      19:   | | int t7
//      20:   | | int t8
//      21:   | | t8 = t3 % 2
//      22:   | | t7 = t8 == 0
//      23:   | | if t7 != 0 goto L25
//      24:   | | jmp L27
//      25:   | | t3 = t3 + 1
//      26:   | | jmp L35
//      27:   | | jmp L38
//      28:   | | int t9
//      29:   | | t9 = 0
//      30:   | | | if t9 < 100 goto L32
//      31:   | | | jmp L35
//      32:   | | | jmp L33
//      33:   | | | t3 = t3 + 1
//      34:   | | | jmp L30
//      35:   | t0 = t0 - 1
//      36:   | t1 = t1 - 1
//      37:   | t2 = t2 - 1
//      38:   | t3 = t3 + 1
//      39:   | jmp L8
//      40:   ret
//fun main():
//       0:   ret 0
void in_out() {
    int a = 1;
    int b = a;
    int c = b;

    for (int i = 0; i < a + b + c; ++i) {
        ++a;
        ++b;
        ++c;
        if (i % 2 == 0) {
            ++i;
        } else {
            for (int j = 0; j < 100; ++i) {
                continue;
            }
            continue;
        }
        --a;
        --b;
        --c;
    }
}

void out_in() {
    int a = 1;
    int b = a;
    int c = b;

    for (int i = 0; i < a + b + c; ++i) {
        ++a;
        ++b;
        ++c;
        if (i % 2 == 0) {
            ++i;
        } else {
            continue;
            for (int j = 0; j < 100; ++i) {
                continue;
            }
        }
        --a;
        --b;
        --c;
    }
}

int main() {
    return 0;
}