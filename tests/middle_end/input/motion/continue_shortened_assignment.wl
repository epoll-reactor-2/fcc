//fun main():
//       0:   int t0
//       1:   t0 = 10
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   int t4
//       8:   int t5
//       9:   | t3 = t2 < 100
//      10:   | if t3 != 0 goto L12
//      11:   | jmp L25
//      12:   | | t5 = t2 % 2
//      13:   | | t4 = t5 == 0
//      14:   | | if t4 != 0 goto L16
//      15:   | | jmp L18
//      16:   | | t2 = t2 + 1
//      17:   | | jmp L23
//      18:   | int t6
//      19:   | int t7
//      20:   | t7 = t0 * 5
//      21:   | t6 = t7
//      22:   | t1 = t1 + t6
//      23:   | t2 = t2 + 1
//      24:   | jmp L9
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
        result += x;
    }

    return result;
}
