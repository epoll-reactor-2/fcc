//fun main(int t0):
//       0:   int t1[2]
//       1:   int * t2
//       2:   t2 = t1 + 0
//       3:   *t2 = 1
//       4:   int * t3
//       5:   t3 = t1 + 1
//       6:   *t3 = 2
//       7:   | if t0 > 0 goto L9
//       8:   | jmp L12
//       9:   | int * t4
//      10:   | t4 = t1 + 0
//      11:   | *t4 = 7
//      12:   int t5
//      13:   int * t6
//      14:   t6 = t1 + 0
//      15:   int * t7
//      16:   t7 = t1 + 1
//      17:   t5 = *t6 + *t7
//      18:   ret t5
int main(int c) {
    int a[2];
    a[0] = 1;
    a[1] = 2;
    if (c > 0) {
        a[0] = 7;
    }
    return a[0] + a[1];
}
