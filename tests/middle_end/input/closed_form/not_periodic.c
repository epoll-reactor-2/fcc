//fun f(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   int t2
//       3:   t2 = 0
//       4:   | if t2 < t0 goto L6
//       5:   | jmp L11
//       6:   | | if t1 < 100 goto L8
//       7:   | | jmp L9
//       8:   | | t1 = t1 + t2
//       9:   | t2 = t2 + 1
//      10:   | jmp L4
//      11:   ret t1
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
