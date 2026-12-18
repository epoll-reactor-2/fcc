//fun main():
//       0:   int t5
//       1:   int t4
//       2:   int t3
//       3:   int t0
//       4:   t0 = 0
//       5:   int t1
//       6:   t1 = 1
//       7:   | int t2
//       8:   | t2 = t1 <= 20
//       9:   | if t2 != 0 goto L11
//      10:   | jmp L16
//      11:   | t3 = t1 * 7
//      12:   | t4 = t3 + 63
//      13:   | t5 = -7 + t4
//      14:   | t0 = t0 + t5
//      15:   | t1 = t1 + 21
//      16:   ret t0
int main() {
    int s = 0;
    for (int i = 1; i <= 20; i += 3) {
        s += i;
        s -= 1;
    }
    return s;
}
