//fun f(int t0, int t1, int t2):
//       0:   int t22
//       1:   int t21
//       2:   int t20
//       3:   int t19
//       4:   int t18
//       5:   int t17
//       6:   int t16
//       7:   int t15
//       8:   int t14
//       9:   int t13
//      10:   int t12
//      11:   int t11
//      12:   int t10
//      13:   int t9
//      14:   int t3
//      15:   t3 = 0
//      16:   int t4
//      17:   t4 = 0
//      18:   int t5
//      19:   t5 = 0
//      20:   | int t6
//      21:   | t6 = t5 < t0
//      22:   | if t6 != 0 goto L24
//      23:   | jmp L42
//      24:   | t9 = t0 - t5
//      25:   | t10 = t1 + t2
//      26:   | t11 = t10 * t9
//      27:   | t3 = t3 + t11
//      28:   | t12 = t9 - 1
//      29:   | t13 = t9 >> 1
//      30:   | t14 = t13 & 2147483647
//      31:   | t15 = t14 * t12
//      32:   | t16 = t9 & 1
//      33:   | t17 = t12 >> 1
//      34:   | t18 = t17 & 2147483647
//      35:   | t19 = t16 * t18
//      36:   | t20 = t15 + t19
//      37:   | t21 = t5 * t9
//      38:   | t22 = t21 + t20
//      39:   | t4 = t4 + t22
//      40:   | t5 = t5 + t9
//      41:   | int t7
//      42:   int t8
//      43:   t8 = t3 + t4
//      44:   ret t8
//fun main():
//       0:   int t0
//       1:   t0 = call f(10, 2, 3)
//       2:   ret t0
int f(int n, int a, int b) {
    int r1 = 0;
    int r2 = 0;
    for (int i = 0; i < n; ++i) {
        r1 += a + b;
        r2 += i;
    }
    return r1 + r2;
}

int main() {
    return f(10, 2, 3);
}
