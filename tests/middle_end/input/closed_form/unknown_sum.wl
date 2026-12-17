//fun f(int t0, int t1):
//       0:   int t6
//       1:   int t5
//       2:   int t2
//       3:   t2.0 = 0
//       4:   int t3
//       5:   t3.0 = 0
//       6:   | int t4
//       7:   | t4.0 = t3.0 < t0
//       8:   | if t4.0 != 0 goto L10
//       9:   | jmp L14
//      10:   | t5.0 = t0 - t3.0
//      11:   | t6.0 = t1 * t5.0
//      12:   | t2.1 = t2.0 + t6.0
//      13:   | t3.1 = t3.0 + t5.0
//            t6.1 = φ(t6.undef, t6.0)
//            t5.1 = φ(t5.undef, t5.0)
//            t3.2 = φ(t3.0, t3.1)
//            t2.2 = φ(t2.0, t2.1)
//      14:   ret t2.2
//fun main():
//       0:   int t0
//       1:   t0.0 = call f(100, 2)
//       2:   ret t0.0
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
