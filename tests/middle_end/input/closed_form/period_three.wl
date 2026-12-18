//fun f(int t0, int t1):
//       0:   int t12
//       1:   int t11
//       2:   int t10
//       3:   int t9
//       4:   int t8
//       5:   int t7
//       6:   int t2
//       7:   t2 = 0
//       8:   int t3
//       9:   t3 = 0
//      10:   | int t4
//      11:   | t4 = t3 < t0
//      12:   | if t4 != 0 goto L14
//      13:   | jmp L24
//      14:   | t7 = t0 - t3
//      15:   | t8 = t7 / 3
//      16:   | t9 = t7 % 3
//      17:   | t10 = 0 < t9
//      18:   | t11 = t8 + t10
//      19:   | t12 = t1 * t11
//      20:   | t2 = t2 + t12
//      21:   | t3 = t3 + t7
//      22:   | int t5
//      23:   | int t6
//      24:   ret t2
//fun main():
//       0:   int t0
//       1:   t0 = call f(10, 7)
//       2:   ret t0
int f(int n, int a) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        if (i % 3 == 0) {
            r += a;
        }
    }
    return r;
}

int main() {
    return f(10, 7);
}
