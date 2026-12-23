//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 10 goto L6
//       5:   | jmp L21
//       6:   | int t2
//       7:   | int t3
//       8:   | t3 = t1 * t1
//       9:   | int t4
//      10:   | t4 = 2 * 3
//      11:   | t2 = t3 + t4
//      12:   | t0 = t0 + t2
//      13:   | int t5
//      14:   | t5 = t1 << 2
//      15:   | t0 = t0 + t5
//      16:   | int t6
//      17:   | t6 = t1 / 2
//      18:   | t0 = t0 - t6
//      19:   | t1 = t1 + 1
//      20:   | jmp L4
//      21:   ret t0
int main() {
    int s = 0;
    for (int i = 0; i < 10; ++i) {
        s += i * i + 2 * 3;
        s += i << 2;
        s -= i / 2;
    }
    return s;
}
