//fun f(int t0, int t1):
//       0:   int t2
//       1:   t2 = 0
//       2:   int t3
//       3:   t3 = 0
//       4:   | if t3 < t0 goto L6
//       5:   | jmp L13
//       6:   | int t4
//       7:   | int t5
//       8:   | t5 = t3 / t1
//       9:   | t4 = t5
//      10:   | t2 = t2 + 1
//      11:   | t3 = t3 + 1
//      12:   | jmp L4
//      13:   ret t2
//fun main():
//       0:   int t0
//       1:   t0 = call f(10, 1)
//       2:   ret t0
int f(int n, int d) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        int t = i / d;
        r += 1;
    }
    return r;
}

int main() {
    return f(10, 1);
}
