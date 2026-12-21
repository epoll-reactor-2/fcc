//fun sum(int t0, int t1):
//       0:   int t16
//       1:   int t13
//       2:   int t12
//       3:   int t11
//       4:   int t10
//       5:   int t9
//       6:   int t8
//       7:   int t7
//       8:   int t6
//       9:   int t5
//      10:   int t4
//      11:   int t2
//      12:   t2 = 0
//      13:   | if 0 < t0 goto L15
//      14:   | jmp L27
//      15:   | t4 = t0
//      16:   | t5 = t1 * t4
//      17:   | t6 = t4 - 1
//      18:   | t7 = t4 >> 1
//      19:   | t8 = t7 & 2147483647
//      20:   | t9 = t8 * t6
//      21:   | t10 = t4 & 1
//      22:   | t11 = t6 >> 1
//      23:   | t12 = t11 & 2147483647
//      24:   | t13 = t10 * t12
//      25:   | t16 = t9 + t13
//      26:   | t2 = t5 + t16
//      27:   ret t2
//fun main():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   t1 = call sum(0, 7)
//       4:   t2 = call sum(1000, 3)
//       5:   t0 = t1 + t2
//       6:   ret t0
int sum(int n, int k) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        r += k;
        r += i;
    }
    return r;
}

int main() {
    return sum(0, 7) + sum(1000, 3);
}
