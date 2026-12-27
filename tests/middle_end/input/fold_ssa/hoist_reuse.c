//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 4 goto L6
//       5:   | jmp L13
//       6:   | int t2
//       7:   | t2 = 10
//       8:   | int t3
//       9:   | t3 = 15
//      10:   | t0 = t0 + 15
//      11:   | t1 = t1 + 1
//      12:   | jmp L4
//      13:   ret t0
int main() {
    int r = 0;
    for (int i = 0; i < 4; ++i) {
        int k = 10;
        int m = k + 5;
        r = r + m;
    }
    return r;
}
