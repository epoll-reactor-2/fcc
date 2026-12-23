//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t0 != 0 goto L6
//       5:   | jmp L20
//       6:   | int t2
//       7:   | t2 = 0
//       8:   | | if t2 & 5 goto L10
//       9:   | | jmp L4
//      10:   | | | int t4
//      11:   | | | t4 = 2 + 3
//      12:   | | | if t2 < t4 goto L14
//      13:   | | | jmp L16
//      14:   | | | t0 = t0 - 1
//      15:   | | | jmp L17
//      16:   | | | t0 = t0 & 1
//      17:   | | t2 = t2 << 1
//      18:   | | jmp L8
//      19:   | jmp L4
//      20:   | if t1 != 0 goto L22
//      21:   | jmp L26
//      22:   | t1 = t1 + 1
//      23:   | t1 = t1 << 1
//      24:   | t1 = t1 - 1
//      25:   | jmp L20
//      26:   ret t0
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