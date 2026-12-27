//fun main():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   int t3
//       4:   int t4
//       5:   int t5
//       6:   int t6
//       7:   int t7
//       8:   t0 = 0
//       9:   t1 = 0
//      10:   t2 = 0
//      11:   | t3 = 10 + 20
//      12:   | t4 = t3 + 30
//      13:   | if t2 < t4 goto L15
//      14:   | jmp L26
//      15:   | | t5 = t1 + 1
//      16:   | | t6 = t5 + 2
//      17:   | | t7 = t6 + 3
//      18:   | | if t7 == 0 goto L20
//      19:   | | jmp L22
//      20:   | | t0 = t0 + 1
//      21:   | | jmp L23
//      22:   | | t0 = t0 - 1
//      23:   | t0 = t0 << 1
//      24:   | t2 = t2 + 1
//      25:   | jmp L11
//      26:   ret t0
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
