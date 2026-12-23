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
//      12:   t6 = t0 * t1
//      13:   t2 = t6
//      14:   int t7
//      15:   | if t4 < 3 goto L17
//      16:   | jmp L26
//      17:   | t5 = 0
//      18:   | | if t5 < 4 goto L20
//      19:   | | jmp L24
//      20:   | | t7 = t3 + t2
//      21:   | | t3 = t7
//      22:   | | t5 = t5 + 1
//      23:   | | jmp L18
//      24:   | t4 = t4 + 1
//      25:   | jmp L15
//      26:   ret t3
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
