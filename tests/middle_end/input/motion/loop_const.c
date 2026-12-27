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
//       9:   t4 = 333 + 444
//      10:   int t5
//      11:   t5 = t0 + t1
//      12:   int t6
//      13:   t6 = t4 + t5
//      14:   | if t3 < 333 goto L16
//      15:   | jmp L19
//      16:   | t2 = t2 + t6
//      17:   | t3 = t3 + 1
//      18:   | jmp L14
//      19:   ret t2 & 1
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
