//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   | if t0 < 10 goto L4
//       3:   | jmp L13
//       4:   | int t1
//       5:   | t1 = 10
//       6:   | | if t1 >= 0 goto L8
//       7:   | | jmp L11
//       8:   | | t0 = t0 - 1
//       9:   | | t1 = t1 - 1
//      10:   | | jmp L6
//      11:   | t0 = t0 + 1
//      12:   | jmp L2
//      13:   ret 0
//--------
//  0: cfg = 0, next = (1)
//  1: cfg = 1, prev = (0), next = (2)
//  2: cfg = 1, prev = (1, 12), next = (4, 3)
//  3: cfg = 2, prev = (2), next = (13)
//  4: cfg = 3, prev = (2), next = (5)
//  5: cfg = 3, prev = (4), next = (6)
//  6: cfg = 3, prev = (5, 10), next = (8, 7)
//  7: cfg = 4, prev = (6), next = (11)
//  8: cfg = 5, prev = (6), next = (9)
//  9: cfg = 5, prev = (8), next = (10)
// 10: cfg = 5, prev = (9), next = (6)
// 11: cfg = 6, prev = (7), next = (12)
// 12: cfg = 6, prev = (11), next = (2)
// 13: cfg = 7, prev = (3)
int main() {
    for (int i = 0; i < 10; ++i) {
        for (int j = 10; j >= 0; --j) {
            --i;
        }
    }
    return 0;
}