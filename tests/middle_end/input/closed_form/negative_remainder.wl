//fun f(int t0, int t1):
//       0:   int t2
//       1:   t2 = 0
//       2:   int t3
//       3:   t3 = t0
//       4:   | int t4
//       5:   | t4 = t3 < t1
//       6:   | if t4 != 0 goto L8
//       7:   | jmp L17
//       8:   | | int t5
//       9:   | | int t6
//      10:   | | t6 = t3 % 2
//      11:   | | t5 = t6 == 1
//      12:   | | if t5 != 0 goto L14
//      13:   | | jmp L15
//      14:   | | t2 = t2 + t3
//      15:   | t3 = t3 + 1
//      16:   | jmp L4
//      17:   ret t2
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
