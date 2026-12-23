//fun f(int t0, int t1):
//       0:   int t11
//       1:   int t10
//       2:   int t9
//       3:   int t8
//       4:   int t7
//       5:   int t6
//       6:   int t2
//       7:   t2 = 0
//       8:   int t3
//       9:   t3 = 0
//      10:   | if t3 < t0 goto L12
//      11:   | jmp L22
//      12:   | t6 = t0 - t3
//      13:   | t7 = t6 / 3
//      14:   | t8 = t6 % 3
//      15:   | t9 = 0 < t8
//      16:   | t10 = t7 + t9
//      17:   | t11 = t1 * t10
//      18:   | t2 = t2 + t11
//      19:   | t3 = t3 + t6
//      20:   | int t4
//      21:   | int t5
//      22:   ret t2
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
