//fun f(int t0, int t1, int t2):
//       0:   int t3
//       1:   t3 = 0
//       2:   int t4
//       3:   t4 = 0
//       4:   int t5
//       5:   t5 = 0
//       6:   int t6
//       7:   | if t4 < t0 goto L9
//       8:   | jmp L16
//       9:   | t6 = t4 * t1
//      10:   | t3 = t3 + t6
//      11:   | t4 = t4 + 1
//      12:   | jmp L7
//      13:   int t7
//      14:   t7 = t1 * t2
//      15:   int t8
//      16:   | if t5 < t3 goto L18
//      17:   | jmp L21
//      18:   | t8 = t5 + t7
//      19:   | t5 = t8 + 1
//      20:   | jmp L16
//      21:   ret t5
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
