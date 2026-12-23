//fun f(int t0, int t1):
//       0:   int t26
//       1:   int t25
//       2:   int t24
//       3:   int t23
//       4:   int t22
//       5:   int t21
//       6:   int t20
//       7:   int t19
//       8:   int t18
//       9:   int t17
//      10:   int t16
//      11:   int t15
//      12:   int t14
//      13:   int t13
//      14:   int t12
//      15:   int t11
//      16:   int t10
//      17:   int t9
//      18:   int t8
//      19:   int t7
//      20:   int t6
//      21:   int t2
//      22:   t2 = 0
//      23:   int t3
//      24:   t3 = t0
//      25:   | if t3 < t1 goto L27
//      26:   | jmp L52
//      27:   | t6 = t1 - t3
//      28:   | t7 = t6 >> 2
//      29:   | t8 = t7 & 1073741823
//      30:   | t9 = t6 & 3
//      31:   | t10 = 1 - t3
//      32:   | t11 = t10 & 3
//      33:   | t12 = t11 < t9
//      34:   | t13 = t8 + t12
//      35:   | t14 = t3 + t11
//      36:   | t15 = t13 - 1
//      37:   | t16 = t13 >> 1
//      38:   | t17 = t16 & 2147483647
//      39:   | t18 = t17 * t15
//      40:   | t19 = t13 & 1
//      41:   | t20 = t15 >> 1
//      42:   | t21 = t20 & 2147483647
//      43:   | t22 = t19 * t21
//      44:   | t23 = t18 + t22
//      45:   | t24 = t14 * t13
//      46:   | t25 = 4 * t23
//      47:   | t26 = t24 + t25
//      48:   | t2 = t2 + t26
//      49:   | t3 = t3 + t6
//      50:   | int t4
//      51:   | int t5
//      52:   ret t2
//fun main():
//       0:   int t0
//       1:   t0 = call f(-5, 10)
//       2:   ret t0
int f(int k, int n) {
    int r = 0;
    for (int i = k; i < n; ++i) {
        if ((i & 3) == 1) {
            r += i;
        }
    }
    return r;
}

int main() {
    return f(-5, 10);
}
