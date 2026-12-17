//fun g(int t0):
//       0:   int t1
//       1:   t1 = t0 + 1
//       2:   ret t1
//fun f(int t0):
//       0:   int t24
//       1:   int t22
//       2:   int t21
//       3:   int t20
//       4:   int t19
//       5:   int t18
//       6:   int t17
//       7:   int t16
//       8:   int t15
//       9:   int t13
//      10:   int t1
//      11:   int t2
//      12:   int t8
//      13:   int t12
//      14:   t1 = 0
//      15:   t2 = 0
//      16:   | if t2 < t0 goto L18
//      17:   | jmp L42
//      18:   | | if t2 > 3 goto L20
//      19:   | | jmp L25
//      20:   | | t1 = t1 * 3
//      21:   | | t8 = t1 * 3
//      22:   | | t1 = t8 + 1
//      23:   | | t8 = t1 * 3
//      24:   | | t1 = t8 + 2
//      25:   | | if 0 < t0 goto L27
//      26:   | | jmp L38
//      27:   | | t13 = t0
//      28:   | | t15 = t13 - 1
//      29:   | | t16 = t13 >> 1
//      30:   | | t17 = t16 & 2147483647
//      31:   | | t18 = t17 * t15
//      32:   | | t19 = t13 & 1
//      33:   | | t20 = t15 >> 1
//      34:   | | t21 = t20 & 2147483647
//      35:   | | t22 = t19 * t21
//      36:   | | t24 = t18 + t22
//      37:   | | t1 = t1 + t24
//      38:   | t2 = t2 + 1
//      39:   | t12 = call g(t1)
//      40:   | t1 = t12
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
