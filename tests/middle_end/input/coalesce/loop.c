//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | int t2
//       5:   | t2 = t1 < 10
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L23
//       8:   | int t3
//       9:   | int t4
//      10:   | t4 = t1 * t1
//      11:   | int t5
//      12:   | t5 = 2 * 3
//      13:   | t3 = t4 + t5
//      14:   | t0 = t0 + t3
//      15:   | int t6
//      16:   | t6 = t1 << 2
//      17:   | t0 = t0 + t6
//      18:   | int t7
//      19:   | t7 = t1 / 2
//      20:   | t0 = t0 - t7
//      21:   | t1 = t1 + 1
//      22:   | jmp L4
//      23:   ret t0
int main() {
    int s = 0;
    for (int i = 0; i < 10; ++i) {
        s += i * i + 2 * 3;
        s += i << 2;
        s -= i / 2;
    }
    return s;
}
