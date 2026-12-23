//fun main():
//       0:   int t0
//       1:   t0 = 10
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   int t4
//       8:   | if t2 < 100 goto L10
//       9:   | jmp L25
//      10:   | | t4 = t2 % 2
//      11:   | | t3 = t4 == 0
//      12:   | | if t3 != 0 goto L14
//      13:   | | jmp L16
//      14:   | | t2 = t2 + 1
//      15:   | | jmp L23
//      16:   | int t5
//      17:   | int t6
//      18:   | t6 = t0 * 5
//      19:   | t5 = t6
//      20:   | int t7
//      21:   | t7 = t1 + t5
//      22:   | t1 = t7
//      23:   | t2 = t2 + 1
//      24:   | jmp L8
//      25:   ret t1
int main() {
    int a = 10;
    int result = 0;

    for (int i = 0; i < 100; ++i) {
        if (i % 2 == 0) {
            ++i;
            continue;
        }

        int x = a * 5;
        result = result + x;
    }

    return result;
}
