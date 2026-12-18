//fun f(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   int t2
//       3:   t2 = 0
//       4:   | int t3
//       5:   | t3 = t2 < t0
//       6:   | if t3 != 0 goto L8
//       7:   | jmp L15
//       8:   | | int t4
//       9:   | | t4 = t1 < 100
//      10:   | | if t4 != 0 goto L12
//      11:   | | jmp L13
//      12:   | | t1 = t1 + t2
//      13:   | t2 = t2 + 1
//      14:   | jmp L4
//      15:   ret t1
//fun main():
//       0:   int t0
//       1:   t0 = call f(10)
//       2:   ret t0
int f(int n) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        if (r < 100) {
            r += i;
        }
    }
    return r;
}

int main() {
    return f(10);
}
