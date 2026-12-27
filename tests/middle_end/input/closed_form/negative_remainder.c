//fun f(int t0, int t1):
//       0:   int t2
//       1:   t2 = 0
//       2:   int t3
//       3:   t3 = t0
//       4:   | if t3 < t1 goto L6
//       5:   | jmp L13
//       6:   | | int t4
//       7:   | | t4 = t3 % 2
//       8:   | | if t4 == 1 goto L10
//       9:   | | jmp L11
//      10:   | | t2 = t2 + t3
//      11:   | t3 = t3 + 1
//      12:   | jmp L4
//      13:   ret t2
//fun main():
//       0:   int t0
//       1:   t0 = call f(-5, 10)
//       2:   ret t0
int f(int k, int n) {
    int r = 0;
    for (int i = k; i < n; ++i) {
        if (i % 2 == 1) {
            r += i;
        }
    }
    return r;
}

int main() {
    return f(-5, 10);
}
