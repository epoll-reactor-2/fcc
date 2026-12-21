//fun main():
//       0:   int t0
//       1:   t0 = 111
//       2:   int t1
//       3:   t1 = 222
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   int t5
//      10:   int t6
//      11:   t6 = 333 + 444
//      12:   t5 = t6
//      13:   int t7
//      14:   int t8
//      15:   t8 = t0 + t1
//      16:   t7 = t8
//      17:   int t9
//      18:   int t10
//      19:   t10 = t5 + t7
//      20:   t9 = t10
//      21:   | t4 = t3 < 333
//      22:   | if t4 != 0 goto L24
//      23:   | jmp L27
//      24:   | t2 = t2 + t9
//      25:   | t3 = t3 + 1
//      26:   | jmp L21
//      27:   int t11
//      28:   t11 = t2 & 1
//      29:   ret t11
int main() {
    int a = 111;
    int b = 222;
    int r = 0;
    for (int i = 0; i < 333; ++i) {
        int acc1 = 333 + 444;
        int acc2 = a + b;
        int acc3 = acc1 + acc2;
        r += acc3;
    }
    return r & 1;
}
