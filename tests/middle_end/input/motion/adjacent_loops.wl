//fun f(int t0, int t1, int t2):
//       0:   int t3
//       1:   t3.0 = 0
//       2:   int t4
//       3:   t4.0 = 0
//       4:   int t5
//       5:   t5.0 = 0
//       6:   int t6
//      10:   int t7
//      11:   int t8
//      15:   int t9
//            | t9.0 = φ(t9.undef, t9.1)
//            | t8.0 = φ(t8.undef, t8.1)
//            | t7.0 = φ(t7.undef, t7.1)
//            | t6.0 = φ(t6.undef, t6.1)
//            | t4.1 = φ(t4.0, t4.2)
//            | t3.1 = φ(t3.0, t3.2)
//       7:   | t6.1 = t4.1 < t0
//       8:   | if t6.1 != 0 goto L12
//       9:   | jmp L20
//      12:   | t8.1 = t4.1 * t1
//      13:   | t7.1 = t3.1 + t8.1
//      14:   | t3.2 = t7.1
//      16:   | t9.1 = t4.1 + 1
//      17:   | t4.2 = t9.1
//      18:   | jmp L7
//      19:   int t10
//      23:   int t11
//      24:   int t12
//      25:   t12.1 = t1 * t2
//      26:   t11.1 = t12.1
//      27:   int t13
//      28:   int t14
//            | t14.0 = φ(t14.undef, t14.1)
//            | t13.0 = φ(t13.undef, t13.1)
//            | t12.0 = φ(t12.undef, t12.1)
//            | t11.0 = φ(t11.undef, t11.1)
//            | t10.0 = φ(t10.undef, t10.1)
//            | t5.1 = φ(t5.0, t5.2)
//      20:   | t10.1 = t5.1 < t3.1
//      21:   | if t10.1 != 0 goto L29
//      22:   | jmp L33
//      29:   | t14.1 = t5.1 + t11.1
//      30:   | t13.1 = t14.1 + 1
//      31:   | t5.2 = t13.1
//      32:   | jmp L20
//      33:   ret t5.1
//fun main():
//       0:   int t0
//       1:   t0.0 = call f(1, 2, 3)
//       2:   ret t0.0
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
