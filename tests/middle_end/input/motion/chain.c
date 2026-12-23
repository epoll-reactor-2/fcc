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
//      13:   t6 = t0 + t1
//      14:   t2 = t6
//      15:   int t7
//      16:   t7 = t2 * t0
//      17:   t3 = t7
//      18:   int t8
//      19:   | if t5 < 4 goto L21
//      20:   | jmp L25
//      21:   | t8 = t4 + t3
//      22:   | t4 = t8
//      23:   | t5 = t5 + 1
//      24:   | jmp L19
//      25:   ret t4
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
