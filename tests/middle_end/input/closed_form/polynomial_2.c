//fun f(int t0):
//       0:   int t24
//       1:   int t23
//       2:   int t22
//       3:   int t21
//       4:   int t20
//       5:   int t19
//       6:   int t18
//       7:   int t17
//       8:   int t16
//       9:   int t15
//      10:   int t14
//      11:   int t13
//      12:   int t12
//      13:   int t11
//      14:   int t10
//      15:   int t9
//      16:   int t8
//      17:   int t7
//      18:   int t6
//      19:   int t5
//      20:   int t1
//      21:   t1 = 0
//      22:   int t2
//      23:   t2 = 0
//      24:   | int t3
//      25:   | t3 = t2 < t0
//      26:   | if t3 != 0 goto L28
//      27:   | jmp L51
//      28:   | t5 = t0 - t2
//      29:   | t6 = t5 - 1
//      30:   | t7 = t5 >> 1
//      31:   | t8 = t7 & 2147483647
//      32:   | t9 = t8 * t6
//      33:   | t10 = t5 & 1
//      34:   | t11 = t6 >> 1
//      35:   | t12 = t11 & 2147483647
//      36:   | t13 = t10 * t12
//      37:   | t14 = t9 + t13
//      38:   | t15 = t2 * t2
//      39:   | t16 = t15 * t5
//      40:   | t17 = 2 * t2
//      41:   | t18 = t17 * t14
//      42:   | t19 = t16 + t18
//      43:   | t20 = t5 * 2
//      44:   | t21 = t20 + -1
//      45:   | t22 = t14 * t21
//      46:   | t23 = t22 * -1431655765
//      47:   | t24 = t19 + t23
//      48:   | t1 = t1 + t24
//      49:   | t2 = t2 + t5
//      50:   | int t4
//      51:   ret t1
//fun main():
//       0:   int t0
//       1:   t0 = call f(5)
//       2:   ret t0
int f(int n) {
    int s = 0;

    for (int i = 0; i < n; ++i) {
        s += i * i;
    }

    return s;
}

int main() {
    return f(5);
}