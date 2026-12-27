//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = t0
//       4:   int t2
//       5:   t2 = t1
//       6:   | t0 = t0 + 1
//       7:   | t1 = t1 + 1
//       8:   | t2 = t2 + 1
//       9:   | | int t3
//      10:   | | t3 = t1 % 2
//      11:   | | if t3 == 0 goto L13
//      12:   | | jmp L15
//      13:   | | t2 = t2 + 1
//      14:   | | jmp L16
//      15:   | | jmp L19
//      16:   | t0 = t0 - 1
//      17:   | t1 = t1 - 1
//      18:   | t2 = t2 - 1
//      19:   | int t4
//      20:   | t4 = t0 + t1
//      21:   | int t5
//      22:   | t5 = t4 + t2
//      23:   | if t5 != 0 goto L6
//      24:   ret 0
int main() {
    int a = 1;
    int b = a;
    int c = b;

    do {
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
    } while (a + b + c);

    return 0;
}