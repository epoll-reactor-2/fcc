//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = t0
//       4:   int t2
//       5:   t2 = t1
//       6:   | int t3
//       7:   | t3 = t0 + t1
//       8:   | int t4
//       9:   | t4 = t3 + t2
//      10:   | if t4 != 0 goto L12
//      11:   | jmp L26
//      12:   | t0 = t0 + 1
//      13:   | t1 = t1 + 1
//      14:   | t2 = t2 + 1
//      15:   | | int t5
//      16:   | | t5 = t1 % 2
//      17:   | | if t5 == 0 goto L19
//      18:   | | jmp L21
//      19:   | | t2 = t2 + 1
//      20:   | | jmp L22
//      21:   | | jmp L6
//      22:   | t0 = t0 - 1
//      23:   | t1 = t1 - 1
//      24:   | t2 = t2 - 1
//      25:   | jmp L6
//      26:   ret 0
int main() {
    int a = 1;
    int b = a;
    int c = b;

    while (a + b + c) {
        ++a;
        ++b;
        ++c;
        if (b % 2 == 0) {
            ++c;
        } else {
            continue;
        }
        --a;
        --b;
        --c;
    }

    return 0;
}