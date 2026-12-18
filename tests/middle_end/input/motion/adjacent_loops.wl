//fun f(int t0, int t1, int t2):
//       0:   int t3
//       1:   t3 = 0
//       2:   int t4
//       3:   t4 = 0
//       4:   int t5
//       5:   t5 = 0
//       6:   int t6
//       7:   int t7
//       8:   int t8
//       9:   int t9
//      10:   | t6 = t4 < t0
//      11:   | if t6 != 0 goto L13
//      12:   | jmp L26
//      13:   | t8 = t4 * t1
//      14:   | t7 = t3 + t8
//      15:   | t3 = t7
//      16:   | t9 = t4 + 1
//      17:   | t4 = t9
//      18:   | jmp L10
//      19:   int t10
//      20:   int t11
//      21:   int t12
//      22:   t12 = t1 * t2
//      23:   t11 = t12
//      24:   int t13
//      25:   int t14
//      26:   | t10 = t5 < t3
//      27:   | if t10 != 0 goto L29
//      28:   | jmp L33
//      29:   | t14 = t5 + t11
//      30:   | t13 = t14 + 1
//      31:   | t5 = t13
//      32:   | jmp L26
//      33:   ret t5
//fun main():
//       0:   int t0
//       1:   t0 = call f(1, 2, 3)
//       2:   ret t0
int f(int n, int a, int b) {
    int r = 0;
    int i = 0;
    int j = 0;
    while (i < n) {
        r = r + i * a;
        i = i + 1;
    }
    while (j < r) {
        int k = a * b;
        j = j + k + 1;
    }
    return j;
}
int main() { return f(1, 2, 3); }
