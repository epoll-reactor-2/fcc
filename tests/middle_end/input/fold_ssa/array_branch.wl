//fun main(int t0):
//       0:   int t1[2]
//       1:   int * t2
//       2:   t2 = t1 + 0
//       3:   *t2 = 1
//       4:   int * t3
//       5:   t3 = t1 + 1
//       6:   *t3 = 2
//       7:   | int t4
//       8:   | t4 = t0 > 0
//       9:   | if t4 != 0 goto L11
//      10:   | jmp L14
//      11:   | int * t5
//      12:   | t5 = t1 + 0
//      13:   | *t5 = 7
//      14:   int t6
//      15:   int * t7
//      16:   t7 = t1 + 0
//      17:   int * t8
//      18:   t8 = t1 + 1
//      19:   t6 = *t7 + *t8
//      20:   ret t6
int main(int c) {
    int a[2];
    a[0] = 1;
    a[1] = 2;
    if (c > 0) {
        a[0] = 7;
    }
    return a[0] + a[1];
}
