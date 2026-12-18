//fun main():
//       0:   int t0
//       1:   t0 = 2
//       2:   int t1
//       3:   t1 = 5
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   t4 = 0
//      10:   int t5
//      11:   int t6
//      12:   int t7
//      13:   int t8
//      14:   t8 = t0 * t1
//      15:   t2 = t8
//      16:   int t9
//      17:   | t5 = t4 < 3
//      18:   | if t5 != 0 goto L20
//      19:   | jmp L30
//      20:   | t6 = 0
//      21:   | | t7 = t6 < 4
//      22:   | | if t7 != 0 goto L24
//      23:   | | jmp L28
//      24:   | | t9 = t3 + t2
//      25:   | | t3 = t9
//      26:   | | t6 = t6 + 1
//      27:   | | jmp L21
//      28:   | t4 = t4 + 1
//      29:   | jmp L17
//      30:   ret t3
int main() {
    int a = 2;
    int b = 5;
    int t = 0;
    int s = 0;
    int i = 0;
    while (i < 3) {
        int j = 0;
        while (j < 4) {
            t = a * b;
            s = s + t;
            ++j;
        }
        ++i;
    }
    return s;
}
