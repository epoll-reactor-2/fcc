//fun f(int t0, int t1):
//       0:   int t2
//       1:   t2 = 0
//       2:   int t3
//       3:   t3 = t0
//       4:   | if t3 < t1 goto L6
//       5:   | jmp L15
//       6:   | | int t4
//       7:   | | int t5
//       8:   | | t5 = t3 % 2
//       9:   | | t4 = t5 == 1
//      10:   | | if t4 != 0 goto L12
//      11:   | | jmp L13
//      12:   | | t2 = t2 + t3
//      13:   | t3 = t3 + 1
//      14:   | jmp L4
//      15:   ret t2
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
