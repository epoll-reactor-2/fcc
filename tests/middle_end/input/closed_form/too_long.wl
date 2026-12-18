//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 0
//       4:   | int t2
//       5:   | t2 = t1 < 100000000
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L15
//       8:   | int t3
//       9:   | int t4
//      10:   | t4 = t0 * 3
//      11:   | t3 = t4 + t1
//      12:   | t0 = t3
//      13:   | t1 = t1 + 1
//      14:   | jmp L4
//      15:   ret t0
int main() {
    int r = 1;

    for (int i = 0; i < 100000000; ++i) {
        r = r * 3 + i;
    }

    return r;
}
