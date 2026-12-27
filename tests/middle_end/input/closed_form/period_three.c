//fun f(int t0, int t1):
//       0:   int t10
//       1:   int t9
//       2:   int t8
//       3:   int t7
//       4:   int t6
//       5:   int t5
//       6:   int t2
//       7:   t2 = 0
//       8:   int t3
//       9:   t3 = 0
//      10:   | if t3 < t0 goto L12
//      11:   | jmp L21
//      12:   | t5 = t0 - t3
//      13:   | t6 = t5 / 3
//      14:   | t7 = t5 % 3
//      15:   | t8 = 0 < t7
//      16:   | t9 = t6 + t8
//      17:   | t10 = t1 * t9
//      18:   | t2 = t2 + t10
//      19:   | t3 = t3 + t5
//      20:   | int t4
//      21:   ret t2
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
