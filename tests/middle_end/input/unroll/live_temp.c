//fun f(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   int t2
//       3:   t2 = 0
//       4:   int t3
//       5:   t3 = 0
//       6:   | if t3 < t0 goto L8
//       7:   | jmp L14
//       8:   | int t4
//       9:   | t4 = t3 * 2
//      10:   | t1 = t4
//      11:   | t2 = t2 + 1
//      12:   | t3 = t3 + 1
//      13:   | jmp L6
//      14:   int t5
//      15:   t5 = t2 + t1
//      16:   ret t5
//fun main():
//       0:   int t0
//       1:   t0 = call f(5)
//       2:   ret t0
int f(int n) {
    int last = 0;
    int r = 0;
    for (int i = 0; i < n; ++i) {
        last = i * 2;
        r += 1;
    }
    return r + last;
}

int main() {
    return f(5);
}
