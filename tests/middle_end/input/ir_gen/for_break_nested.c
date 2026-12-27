//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   | if t2 < 8 goto L8
//       7:   | jmp L25
//       8:   | | if t2 == 2 goto L10
//       9:   | | jmp L12
//      10:   | | t1 = 100
//      11:   | | jmp L25
//      12:   | int t3
//      13:   | t3 = 0
//      14:   | | if t3 < 3 goto L16
//      15:   | | jmp L22
//      16:   | | | if t3 == 1 goto L18
//      17:   | | | jmp L19
//      18:   | | | jmp L22
//      19:   | | t0 = t0 + 1
//      20:   | | t3 = t3 + 1
//      21:   | | jmp L14
//      22:   | t1 = t2
//      23:   | t2 = t2 + 1
//      24:   | jmp L6
//      25:   int t4
//      26:   t4 = t0 * 1000
//      27:   ret t4 + t1
int main() {
    int s = 0;
    int t = 0;

    for (int i = 0; i < 8; ++i) {
        if (i == 2) {
            t = 100;
            break;
        }
        for (int j = 0; j < 3; ++j) {
            if (j == 1) {
                break;
            }
            s = s + 1;
        }
        t = i;
    }

    return s * 1000 + t;
}
