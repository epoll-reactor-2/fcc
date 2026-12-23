//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t0 < 6 goto L6
//       5:   | jmp L30
//       6:   | t0 = t0 + 1
//       7:   | | if t0 == 3 goto L9
//       8:   | | jmp L10
//       9:   | | jmp L4
//      10:   | int t2
//      11:   | t2 = 0
//      12:   | | t2 = t2 + 1
//      13:   | | | if t2 == 2 goto L15
//      14:   | | | jmp L16
//      15:   | | | jmp L22
//      16:   | | | if t2 == 4 goto L18
//      17:   | | | jmp L19
//      18:   | | | jmp L23
//      19:   | | int t3
//      20:   | | t3 = t1 + t2
//      21:   | | t1 = t3
//      22:   | | if t2 < 9 goto L12
//      23:   | | if t0 == 5 goto L25
//      24:   | | jmp L26
//      25:   | | jmp L30
//      26:   | int t4
//      27:   | t4 = t1 + 100
//      28:   | t1 = t4
//      29:   | jmp L4
//      30:   ret t1
int main() {
    int i = 0;
    int s = 0;

    while (i < 6) {
        ++i;
        if (i == 3) {
            continue;
        }
        int j = 0;
        do {
            ++j;
            if (j == 2) {
                continue;
            }
            if (j == 4) {
                break;
            }
            s = s + j;
        } while (j < 9);
        if (i == 5) {
            break;
        }
        s = s + 100;
    }

    return s;
}
