//fun f(int t0, int t1):
//       0:   int t5
//       1:   int t4
//       2:   int t2
//       3:   t2 = 0
//       4:   int t3
//       5:   t3 = 0
//       6:   | if t3 < t0 goto L8
//       7:   | jmp L12
//       8:   | t4 = t0 - t3
//       9:   | t5 = t1 * t4
//      10:   | t2 = t2 + t5
//      11:   | t3 = t3 + t4
//      12:   ret t2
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
