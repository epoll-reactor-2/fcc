//fun main():
//       0:   int t8
//       1:   int t7
//       2:   int t6
//       3:   int t5
//       4:   int t4
//       5:   int t3
//       6:   int t0
//       7:   t0 = 0
//       8:   int t1
//       9:   t1 = 0
//      10:   | if t1 < 100000 goto L12
//      11:   | jmp L21
//      12:   | t3 = t1 * t1
//      13:   | t4 = t3 * 100000
//      14:   | t5 = 2 * t1
//      15:   | t6 = t5 * 704982704
//      16:   | t7 = t4 + t6
//      17:   | t8 = t7 + 216474736
//      18:   | t0 = t0 + t8
//      19:   | t1 = t1 + 100000
//      20:   | int t2
//      21:   ret t0
int main() {
    int s = 0;

    /* Wraps around modulo 2^32, as at run time. */
    for (int i = 0; i < 100000; ++i) {
        s += i * i;
    }

    return s;
}
