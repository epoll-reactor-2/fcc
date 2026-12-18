//fun main():
//       0:   int t0
//       1:   t0 = 6
//       2:   int t1
//       3:   t1 = 7
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   t4 = 0
//      10:   int t5
//      11:   int t6
//      12:   | t5 = t4 < 5
//      13:   | if t5 != 0 goto L15
//      14:   | jmp L26
//      15:   | | t6 = t4 < 2
//      16:   | | if t6 != 0 goto L18
//      17:   | | jmp L24
//      18:   | | int t7
//      19:   | | t7 = t0 * t1
//      20:   | | t2 = t7
//      21:   | | int t8
//      22:   | | t8 = t3 + t2
//      23:   | | t3 = t8
//      24:   | t4 = t4 + 1
//      25:   | jmp L12
//      26:   ret t3
int main() {
    int a = 6;
    int b = 7;
    int t = 0;
    int s = 0;
    int i = 0;
    while (i < 5) {
        if (i < 2) {
            t = a * b;
            s = s + t;
        }
        ++i;
    }
    return s;
}
