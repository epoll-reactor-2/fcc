//fun main():
//       0:   int t0
//       1:   t0 = 2
//       2:   int t1
//       3:   t1 = 3
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   t4 = 0
//      10:   int t5
//      11:   t5 = 0
//      12:   int t6
//      13:   int t7
//      14:   t7 = t0 + t1
//      15:   t2 = t7
//      16:   int t8
//      17:   t8 = t2 * t0
//      18:   t3 = t8
//      19:   int t9
//      20:   | t6 = t5 < 4
//      21:   | if t6 != 0 goto L23
//      22:   | jmp L27
//      23:   | t9 = t4 + t3
//      24:   | t4 = t9
//      25:   | t5 = t5 + 1
//      26:   | jmp L20
//      27:   ret t4
int main() {
    int a = 2;
    int b = 3;
    int x = 0;
    int y = 0;
    int s = 0;
    int i = 0;
    while (i < 4) {
        x = a + b;
        y = x * a;
        s = s + y;
        ++i;
    }
    return s;
}
