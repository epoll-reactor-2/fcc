//fun main():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   int t3
//       4:   int t4
//       5:   int t5
//       6:   int t6
//       7:   int t7
//       8:   int t8
//       9:   int t9
//      10:   t0 = 0
//      11:   t1 = 0
//      12:   t2 = 0
//      13:   | t5 = 10 + 20
//      14:   | t4 = t5 + 30
//      15:   | t3 = t2 < t4
//      16:   | if t3 != 0 goto L18
//      17:   | jmp L30
//      18:   | | t9 = t1 + 1
//      19:   | | t8 = t9 + 2
//      20:   | | t7 = t8 + 3
//      21:   | | t6 = t7 == 0
//      22:   | | if t6 != 0 goto L24
//      23:   | | jmp L26
//      24:   | | t0 = t0 + 1
//      25:   | | jmp L27
//      26:   | | t0 = t0 - 1
//      27:   | t0 = t0 << 1
//      28:   | t2 = t2 + 1
//      29:   | jmp L13
//      30:   ret t0
int main() {
    int result = 0;
    int tmp = 0;

    for (int i = 0; i < 10 + 20 + 30; ++i) {
        if (tmp + 1 + 2 + 3 == 0) {
            ++result;
        } else {
            --result;
        }

        result <<= 1;
    }

    return result;
}
