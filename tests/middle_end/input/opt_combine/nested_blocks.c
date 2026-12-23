//fun g(int t0):
//       0:   int t1
//       1:   t1 = t0 + 1
//       2:   ret t1
//fun f(int t0):
//       0:   int t20
//       1:   int t17
//       2:   int t16
//       3:   int t15
//       4:   int t14
//       5:   int t13
//       6:   int t12
//       7:   int t11
//       8:   int t10
//       9:   int t9
//      10:   int t1
//      11:   int t2
//      12:   int t5
//      13:   int t8
//      14:   t1 = 0
//      15:   t2 = 0
//      16:   | if t2 < t0 goto L18
//      17:   | jmp L42
//      18:   | | if t2 > 3 goto L20
//      19:   | | jmp L25
//      20:   | | t1 = t1 * 3
//      21:   | | t5 = t1 * 3
//      22:   | | t1 = t5 + 1
//      23:   | | t5 = t1 * 3
//      24:   | | t1 = t5 + 2
//      25:   | | if 0 < t0 goto L27
//      26:   | | jmp L38
//      27:   | | t9 = t0
//      28:   | | t10 = t9 - 1
//      29:   | | t11 = t9 >> 1
//      30:   | | t12 = t11 & 2147483647
//      31:   | | t13 = t12 * t10
//      32:   | | t14 = t9 & 1
//      33:   | | t15 = t10 >> 1
//      34:   | | t16 = t15 & 2147483647
//      35:   | | t17 = t14 * t16
//      36:   | | t20 = t13 + t17
//      37:   | | t1 = t1 + t20
//      38:   | t2 = t2 + 1
//      39:   | t8 = call g(t1)
//      40:   | t1 = t8
//      41:   | jmp L16
//      42:   ret t1
//fun main():
//       0:   int t0
//       1:   t0 = call f(1)
//       2:   ret t0
int g(int a) { return a + 1; }
int f(int n) {
    int r = 0;
    int i = 0;
    while (i < n) {
        if (i > 3) {
            for (int j = 0; j < 3; ++j) {
                r = r * 3 + j;
            }
        }
        for (int j = 0; j < n; ++j) {
            r += j;
        }
        i = i + 1;
        r = g(r);
    }
    return r;
}
int main() { return f(1); }
