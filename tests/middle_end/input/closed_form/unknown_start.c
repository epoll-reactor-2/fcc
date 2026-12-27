//fun f(int t0, int t1):
//       0:   int t25
//       1:   int t24
//       2:   int t23
//       3:   int t22
//       4:   int t21
//       5:   int t20
//       6:   int t19
//       7:   int t18
//       8:   int t17
//       9:   int t16
//      10:   int t15
//      11:   int t14
//      12:   int t13
//      13:   int t12
//      14:   int t11
//      15:   int t10
//      16:   int t9
//      17:   int t8
//      18:   int t7
//      19:   int t6
//      20:   int t5
//      21:   int t2
//      22:   t2 = 0
//      23:   int t3
//      24:   t3 = t0
//      25:   | if t3 < t1 goto L27
//      26:   | jmp L51
//      27:   | t5 = t1 - t3
//      28:   | t6 = t5 >> 2
//      29:   | t7 = t6 & 1073741823
//      30:   | t8 = t5 & 3
//      31:   | t9 = 1 - t3
//      32:   | t10 = t9 & 3
//      33:   | t11 = t10 < t8
//      34:   | t12 = t7 + t11
//      35:   | t13 = t3 + t10
//      36:   | t14 = t12 - 1
//      37:   | t15 = t12 >> 1
//      38:   | t16 = t15 & 2147483647
//      39:   | t17 = t16 * t14
//      40:   | t18 = t12 & 1
//      41:   | t19 = t14 >> 1
//      42:   | t20 = t19 & 2147483647
//      43:   | t21 = t18 * t20
//      44:   | t22 = t17 + t21
//      45:   | t23 = t13 * t12
//      46:   | t24 = 4 * t22
//      47:   | t25 = t23 + t24
//      48:   | t2 = t2 + t25
//      49:   | t3 = t3 + t5
//      50:   | int t4
//      51:   ret t2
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
