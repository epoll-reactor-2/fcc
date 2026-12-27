//fun f(int t0, int t1, int t2):
//       0:   int t20
//       1:   int t19
//       2:   int t18
//       3:   int t17
//       4:   int t16
//       5:   int t15
//       6:   int t14
//       7:   int t13
//       8:   int t12
//       9:   int t11
//      10:   int t10
//      11:   int t9
//      12:   int t8
//      13:   int t7
//      14:   int t3
//      15:   t3 = 0
//      16:   int t4
//      17:   t4 = 0
//      18:   int t5
//      19:   t5 = 0
//      20:   | if t5 < t0 goto L22
//      21:   | jmp L40
//      22:   | t7 = t0 - t5
//      23:   | t8 = t1 + t2
//      24:   | t9 = t8 * t7
//      25:   | t3 = t3 + t9
//      26:   | t10 = t7 - 1
//      27:   | t11 = t7 >> 1
//      28:   | t12 = t11 & 2147483647
//      29:   | t13 = t12 * t10
//      30:   | t14 = t7 & 1
//      31:   | t15 = t10 >> 1
//      32:   | t16 = t15 & 2147483647
//      33:   | t17 = t14 * t16
//      34:   | t18 = t13 + t17
//      35:   | t19 = t5 * t7
//      36:   | t20 = t19 + t18
//      37:   | t4 = t4 + t20
//      38:   | t5 = t5 + t7
//      39:   | int t6
//      40:   ret t3 + t4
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
