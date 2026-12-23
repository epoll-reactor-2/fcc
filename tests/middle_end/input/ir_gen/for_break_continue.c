//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 10 goto L6
//       5:   | jmp L20
//       6:   | | if t1 == 7 goto L8
//       7:   | | jmp L9
//       8:   | | jmp L20
//       9:   | | if t1 == 1 goto L11
//      10:   | | jmp L12
//      11:   | | jmp L18
//      12:   | int t2
//      13:   | t2 = t0 + t1
//      14:   | t0 = t2
//      15:   | | if t0 > 8 goto L17
//      16:   | | jmp L18
//      17:   | | jmp L20
//      18:   | t1 = t1 + 1
//      19:   | jmp L4
//      20:   ret t0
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
