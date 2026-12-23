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
//      10:   t5 = 333 + 444
//      11:   t4 = t5
//      12:   int t6
//      13:   int t7
//      14:   t7 = t0 + t1
//      15:   t6 = t7
//      16:   int t8
//      17:   int t9
//      18:   t9 = t4 + t6
//      19:   t8 = t9
//      20:   | if t3 < 333 goto L22
//      21:   | jmp L25
//      22:   | t2 = t2 + t8
//      23:   | t3 = t3 + 1
//      24:   | jmp L20
//      25:   int t10
//      26:   t10 = t2 & 1
//      27:   ret t10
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
