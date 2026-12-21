//fun main():
//       0:   int t9
//       1:   int t8
//       2:   int t7
//       3:   int t6
//       4:   int t5
//       5:   int t4
//       6:   int t0
//       7:   t0 = 0
//       8:   int t1
//       9:   t1 = 0
//      10:   | int t2
//      11:   | t2 = t1 < 100000
//      12:   | if t2 != 0 goto L14
//      13:   | jmp L23
//      14:   | t4 = t1 * t1
//      15:   | t5 = t4 * 100000
//      16:   | t6 = 2 * t1
//      17:   | t7 = t6 * 704982704
//      18:   | t8 = t5 + t7
//      19:   | t9 = t8 + 216474736
//      20:   | t0 = t0 + t9
//      21:   | t1 = t1 + 100000
//      22:   | int t3
//      23:   ret t0
int main() {
    int s = 0;

    /* Wraps around modulo 2^32, as at run time. */
    for (int i = 0; i < 100000; ++i) {
        s += i * i;
    }

    return s;
}
