//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t0 != 0 goto L6
//       5:   | jmp L22
//       6:   | int t2
//       7:   | t2 = 0
//       8:   | | int t3
//       9:   | | t3 = t2 & 5
//      10:   | | if t3 != 0 goto L12
//      11:   | | jmp L4
//      12:   | | | int t5
//      13:   | | | t5 = 2 + 3
//      14:   | | | if t2 < t5 goto L16
//      15:   | | | jmp L18
//      16:   | | | t0 = t0 - 1
//      17:   | | | jmp L19
//      18:   | | | t0 = t0 & 1
//      19:   | | t2 = t2 << 1
//      20:   | | jmp L8
//      21:   | jmp L4
//      22:   | if t1 != 0 goto L24
//      23:   | jmp L28
//      24:   | t1 = t1 + 1
//      25:   | t1 = t1 << 1
//      26:   | t1 = t1 - 1
//      27:   | jmp L22
//      28:   ret t0
int main() {
    int i = 0;
    int j = 0;

    while (i) {
        for (int x = 0; x & 5; x <<= 1) {
            if (x < 2 + 3) {
                --i;
            } else {
                i = i & 1;
            }
        }
    }

    while (j) {
        ++j;
        j = j << 1;
        --j;
    }

    return i;
}