//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | int t2
//       5:   | t2 = t1 < 4
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L15
//       8:   | int t3
//       9:   | int t4
//      10:   | t4 = 3 - t1
//      11:   | t3 = 100 / t4
//      12:   | t0 = t0 + t3
//      13:   | t1 = t1 + 1
//      14:   | jmp L4
//      15:   ret t0
int main() {
    int r = 0;

    for (int i = 0; i < 4; ++i) {
        r += 100 / (3 - i);
    }

    return r;
}
