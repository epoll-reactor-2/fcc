//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 3 goto L6
//       5:   | jmp L23
//       6:   | int t2
//       7:   | t2 = 4
//       8:   | int t3
//       9:   | t3 = 0
//      10:   | | if t3 < 2 goto L12
//      11:   | | jmp L21
//      12:   | | int t4
//      13:   | | int t5
//      14:   | | t5 = 12
//      15:   | | t4 = 12
//      16:   | | int t6
//      17:   | | t6 = t0 + 12
//      18:   | | t0 = t6
//      19:   | | t3 = t3 + 1
//      20:   | | jmp L10
//      21:   | t1 = t1 + 1
//      22:   | jmp L4
//      23:   ret t0
int main() {
    int r = 0;
    for (int i = 0; i < 3; ++i) {
        int base = 4;
        for (int j = 0; j < 2; ++j) {
            int step = base * 3;
            r = r + step;
        }
    }
    return r;
}
