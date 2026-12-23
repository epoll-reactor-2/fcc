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
//       9:   | if t4 < t0 goto L11
//      10:   | jmp L23
//      11:   | t7 = t4 * t1
//      12:   | t6 = t3 + t7
//      13:   | t3 = t6
//      14:   | t8 = t4 + 1
//      15:   | t4 = t8
//      16:   | jmp L9
//      17:   int t9
//      18:   int t10
//      19:   t10 = t1 * t2
//      20:   t9 = t10
//      21:   int t11
//      22:   int t12
//      23:   | if t5 < t3 goto L25
//      24:   | jmp L29
//      25:   | t12 = t5 + t9
//      26:   | t11 = t12 + 1
//      27:   | t5 = t11
//      28:   | jmp L23
//      29:   ret t5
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
