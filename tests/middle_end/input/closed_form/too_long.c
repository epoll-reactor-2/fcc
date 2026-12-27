//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 100000000 goto L6
//       5:   | jmp L11
//       6:   | int t2
//       7:   | t2 = t0 * 3
//       8:   | t0 = t2 + t1
//       9:   | t1 = t1 + 1
//      10:   | jmp L4
//      11:   ret t0
int main() {
    int r = 1;

    for (int i = 0; i < 100000000; ++i) {
        r = r * 3 + i;
    }

    return r;
}
