//fun main():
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
//      13:   | jmp L29
//      14:   | t0 = t0 + 1
//      15:   | t1 = t1 + 1
//      16:   | t2 = t2 + 1
//      17:   | | int t6
//      18:   | | t6 = t3 % 2
//      19:   | | if t6 == 0 goto L21
//      20:   | | jmp L23
//      21:   | | t3 = t3 + 1
//      22:   | | jmp L24
//      23:   | | jmp L27
//      24:   | t0 = t0 - 1
//      25:   | t1 = t1 - 1
//      26:   | t2 = t2 - 1
//      27:   | t3 = t3 + 1
//      28:   | jmp L8
//      29:   ret 0
int main() {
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
        }
        --a;
        --b;
        --c;
    }

    return 0;
}