//fun f(int t0):
//       0:   int t23
//       1:   int t22
//       2:   int t21
//       3:   int t20
//       4:   int t19
//       5:   int t18
//       6:   int t17
//       7:   int t16
//       8:   int t15
//       9:   int t14
//      10:   int t13
//      11:   int t12
//      12:   int t11
//      13:   int t10
//      14:   int t9
//      15:   int t8
//      16:   int t7
//      17:   int t6
//      18:   int t5
//      19:   int t4
//      20:   int t1
//      21:   t1 = 0
//      22:   int t2
//      23:   t2 = 0
//      24:   | if t2 < t0 goto L26
//      25:   | jmp L49
//      26:   | t4 = t0 - t2
//      27:   | t5 = t4 - 1
//      28:   | t6 = t4 >> 1
//      29:   | t7 = t6 & 2147483647
//      30:   | t8 = t7 * t5
//      31:   | t9 = t4 & 1
//      32:   | t10 = t5 >> 1
//      33:   | t11 = t10 & 2147483647
//      34:   | t12 = t9 * t11
//      35:   | t13 = t8 + t12
//      36:   | t14 = t2 * t2
//      37:   | t15 = t14 * t4
//      38:   | t16 = 2 * t2
//      39:   | t17 = t16 * t13
//      40:   | t18 = t15 + t17
//      41:   | t19 = t4 * 2
//      42:   | t20 = t19 + -1
//      43:   | t21 = t13 * t20
//      44:   | t22 = t21 * -1431655765
//      45:   | t23 = t18 + t22
//      46:   | t1 = t1 + t23
//      47:   | t2 = t2 + t4
//      48:   | int t3
//      49:   ret t1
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