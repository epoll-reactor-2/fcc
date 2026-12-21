//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | int t2
//       5:   | t2 = t1 < 3
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L27
//       8:   | int t3
//       9:   | t3 = 4
//      10:   | int t4
//      11:   | t4 = 0
//      12:   | | int t5
//      13:   | | t5 = t4 < 2
//      14:   | | if t5 != 0 goto L16
//      15:   | | jmp L25
//      16:   | | int t6
//      17:   | | int t7
//      18:   | | t7 = 12
//      19:   | | t6 = 12
//      20:   | | int t8
//      21:   | | t8 = t0 + 12
//      22:   | | t0 = t8
//      23:   | | t4 = t4 + 1
//      24:   | | jmp L12
//      25:   | t1 = t1 + 1
//      26:   | jmp L4
//      27:   ret t0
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
