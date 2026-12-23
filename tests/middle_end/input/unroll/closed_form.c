//fun f(int t0, int t1, int t2):
//       0:   int t21
//       1:   int t20
//       2:   int t19
//       3:   int t18
//       4:   int t17
//       5:   int t16
//       6:   int t15
//       7:   int t14
//       8:   int t13
//       9:   int t12
//      10:   int t11
//      11:   int t10
//      12:   int t9
//      13:   int t8
//      14:   int t3
//      15:   t3 = 0
//      16:   int t4
//      17:   t4 = 0
//      18:   int t5
//      19:   t5 = 0
//      20:   | if t5 < t0 goto L22
//      21:   | jmp L40
//      22:   | t8 = t0 - t5
//      23:   | t9 = t1 + t2
//      24:   | t10 = t9 * t8
//      25:   | t3 = t3 + t10
//      26:   | t11 = t8 - 1
//      27:   | t12 = t8 >> 1
//      28:   | t13 = t12 & 2147483647
//      29:   | t14 = t13 * t11
//      30:   | t15 = t8 & 1
//      31:   | t16 = t11 >> 1
//      32:   | t17 = t16 & 2147483647
//      33:   | t18 = t15 * t17
//      34:   | t19 = t14 + t18
//      35:   | t20 = t5 * t8
//      36:   | t21 = t20 + t19
//      37:   | t4 = t4 + t21
//      38:   | t5 = t5 + t8
//      39:   | int t6
//      40:   int t7
//      41:   t7 = t3 + t4
//      42:   ret t7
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
