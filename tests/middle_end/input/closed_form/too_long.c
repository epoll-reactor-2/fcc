//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 100000000 goto L6
//       5:   | jmp L13
//       6:   | int t2
//       7:   | int t3
//       8:   | t3 = t0 * 3
//       9:   | t2 = t3 + t1
//      10:   | t0 = t2
//      11:   | t1 = t1 + 1
//      12:   | jmp L4
//      13:   ret t0
int main() {
    int r = 1;

    for (int i = 0; i < 100000000; ++i) {
        r = r * 3 + i;
    }

    return r;
}
