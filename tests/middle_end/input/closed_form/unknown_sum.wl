//fun f(int t0, int t1):
//       0:   int t6
//       1:   int t5
//       2:   int t2
//       3:   t2 = 0
//       4:   int t3
//       5:   t3 = 0
//       6:   | int t4
//       7:   | t4 = t3 < t0
//       8:   | if t4 != 0 goto L10
//       9:   | jmp L14
//      10:   | t5 = t0 - t3
//      11:   | t6 = t1 * t5
//      12:   | t2 = t2 + t6
//      13:   | t3 = t3 + t5
//      14:   ret t2
//fun main():
//       0:   int t0
//       1:   t0 = call f(100, 2)
//       2:   ret t0
int f(int n, int scale)
{
    int r = 0;
    for (int i = 0; i < n; ++i) {
        r += scale;
    }
    return r;
}

int main() {
    return f(100, 2);
}
