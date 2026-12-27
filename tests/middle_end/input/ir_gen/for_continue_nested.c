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
//       9:   | t4 = t0 + t1
//      10:   | int t5
//      11:   | t5 = t4 + t2
//      12:   | if t3 < t5 goto L14
//      13:   | jmp L36
//      14:   | t0 = t0 + 1
//      15:   | t1 = t1 + 1
//      16:   | t2 = t2 + 1
//      17:   | | int t6
//      18:   | | t6 = t3 % 2
//      19:   | | if t6 == 0 goto L21
//      20:   | | jmp L23
//      21:   | | t3 = t3 + 1
//      22:   | | jmp L31
//      23:   | | int t7
//      24:   | | t7 = 0
//      25:   | | | if t7 < 100 goto L27
//      26:   | | | jmp L30
//      27:   | | | jmp L28
//      28:   | | | t3 = t3 + 1
//      29:   | | | jmp L25
//      30:   | | jmp L34
//      31:   | t0 = t0 - 1
//      32:   | t1 = t1 - 1
//      33:   | t2 = t2 - 1
//      34:   | t3 = t3 + 1
//      35:   | jmp L8
//      36:   ret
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
//       9:   | t4 = t0 + t1
//      10:   | int t5
//      11:   | t5 = t4 + t2
//      12:   | if t3 < t5 goto L14
//      13:   | jmp L36
//      14:   | t0 = t0 + 1
//      15:   | t1 = t1 + 1
//      16:   | t2 = t2 + 1
//      17:   | | int t6
//      18:   | | t6 = t3 % 2
//      19:   | | if t6 == 0 goto L21
//      20:   | | jmp L23
//      21:   | | t3 = t3 + 1
//      22:   | | jmp L31
//      23:   | | jmp L34
//      24:   | | int t7
//      25:   | | t7 = 0
//      26:   | | | if t7 < 100 goto L28
//      27:   | | | jmp L31
//      28:   | | | jmp L29
//      29:   | | | t3 = t3 + 1
//      30:   | | | jmp L26
//      31:   | t0 = t0 - 1
//      32:   | t1 = t1 - 1
//      33:   | t2 = t2 - 1
//      34:   | t3 = t3 + 1
//      35:   | jmp L8
//      36:   ret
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