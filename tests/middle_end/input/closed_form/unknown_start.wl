//fun f(int t0, int t1):
//       0:   int t27
//       1:   int t26
//       2:   int t25
//       3:   int t24
//       4:   int t23
//       5:   int t22
//       6:   int t21
//       7:   int t20
//       8:   int t19
//       9:   int t18
//      10:   int t17
//      11:   int t16
//      12:   int t15
//      13:   int t14
//      14:   int t13
//      15:   int t12
//      16:   int t11
//      17:   int t10
//      18:   int t9
//      19:   int t8
//      20:   int t7
//      21:   int t2
//      22:   t2 = 0
//      23:   int t3
//      24:   t3 = t0
//      25:   | int t4
//      26:   | t4 = t3 < t1
//      27:   | if t4 != 0 goto L29
//      28:   | jmp L54
//      29:   | t7 = t1 - t3
//      30:   | t8 = t7 >> 2
//      31:   | t9 = t8 & 1073741823
//      32:   | t10 = t7 & 3
//      33:   | t11 = 1 - t3
//      34:   | t12 = t11 & 3
//      35:   | t13 = t12 < t10
//      36:   | t14 = t9 + t13
//      37:   | t15 = t3 + t12
//      38:   | t16 = t14 - 1
//      39:   | t17 = t14 >> 1
//      40:   | t18 = t17 & 2147483647
//      41:   | t19 = t18 * t16
//      42:   | t20 = t14 & 1
//      43:   | t21 = t16 >> 1
//      44:   | t22 = t21 & 2147483647
//      45:   | t23 = t20 * t22
//      46:   | t24 = t19 + t23
//      47:   | t25 = t15 * t14
//      48:   | t26 = 4 * t24
//      49:   | t27 = t25 + t26
//      50:   | t2 = t2 + t27
//      51:   | t3 = t3 + t7
//      52:   | int t5
//      53:   | int t6
//      54:   ret t2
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
