//fun collatz(int t0):
//       0:   int t1
//       1:   int t4
//       2:   int t7
//       3:   t1 = 0
//       4:   | if t0 != 1 goto L6
//       5:   | jmp L15
//       6:   | | t4 = t0 % 2
//       7:   | | if t4 == 0 goto L9
//       8:   | | jmp L11
//       9:   | | t0 = t0 / 2
//      10:   | | jmp L13
//      11:   | | t7 = 3 * t0
//      12:   | | t0 = t7 + 1
//      13:   | t1 = t1 + 1
//      14:   | jmp L4
//      15:   ret t1
//fun main():
//       0:   int t8
//       1:   int t9
//       2:   t9 = call collatz(27)
//       3:   t8 = 111 == t9
//       4:   ret t8
int collatz(int n) {
    int steps = 0;

    while (n != 1) {
        if (n % 2 == 0) {
            n = n / 2;
        } else {
            n = 3 * n + 1;
        }
        ++steps;
    }

    return steps;
}

int main() {
    int known = 27;
    int steps = 0;

    while (known != 1) {
        if (known % 2 == 0) {
            known = known / 2;
        } else {
            known = 3 * known + 1;
        }
        ++steps;
    }

    return steps == collatz(27);
}
