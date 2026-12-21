//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | int t2
//       5:   | t2 = t1 < 10
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L28
//       8:   | | int t3
//       9:   | | t3 = t1 == 7
//      10:   | | if t3 != 0 goto L12
//      11:   | | jmp L13
//      12:   | | jmp L28
//      13:   | | int t4
//      14:   | | t4 = t1 == 1
//      15:   | | if t4 != 0 goto L17
//      16:   | | jmp L18
//      17:   | | jmp L26
//      18:   | int t5
//      19:   | t5 = t0 + t1
//      20:   | t0 = t5
//      21:   | | int t6
//      22:   | | t6 = t0 > 8
//      23:   | | if t6 != 0 goto L25
//      24:   | | jmp L26
//      25:   | | jmp L28
//      26:   | t1 = t1 + 1
//      27:   | jmp L4
//      28:   ret t0
int main() {
    int s = 0;

    for (int i = 0; i < 10; ++i) {
        if (i == 7) {
            break;
        }
        if (i == 1) {
            continue;
        }
        s = s + i;
        if (s > 8) {
            break;
        }
    }

    return s;
}
