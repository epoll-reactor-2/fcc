//fun main(int t0):
//       0:   int t1
//       1:   t1 = 1
//       2:   int t2
//       3:   t2 = 2
//       4:   | if t0 != 0 goto L6
//       5:   | jmp L8
//       6:   | t1 = t1 + 1
//       7:   | jmp L9
//       8:   | t1 = t1 - 1
//       9:   | if t2 != 0 goto L11
//      10:   | jmp L18
//      11:   | int t3
//      12:   | t3 = 0
//      13:   | | if t3 < 10 goto L15
//      14:   | | jmp L18
//      15:   | | t3 = t3 + 1
//      16:   | | t2 = t2 + 1
//      17:   | | jmp L13
//      18:   ret t1
//--------
//instr  0: depends on ()
//instr  1: depends on ()
//instr  2: depends on ()
//instr  3: depends on ()
//instr  4: depends on ()
//instr  5: depends on ()
//instr  6: depends on (0, 1, 6)
//instr  7: depends on ()
//instr  8: depends on (0, 1, 6, 8)
//instr  9: depends on (2, 3)
//instr 10: depends on ()
//instr 11: depends on ()
//instr 12: depends on ()
//instr 13: depends on (11, 12)
//instr 14: depends on ()
//instr 15: depends on (11, 12, 15)
//instr 16: depends on (2, 3, 16)
//instr 17: depends on ()
//instr 18: depends on (0, 1, 6, 8)
int main(int arg) {
    int a = 1;
    int b = 2;

    if (arg) {
        ++a;
    } else {
        --a;
    }

    if (b) {
        int i = 0;
        while (i < 10) {
            ++i;
            ++b;
        }
    }

    return a;
}