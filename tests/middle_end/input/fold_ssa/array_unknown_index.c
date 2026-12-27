//fun main(int t0):
//       0:   int t1[3]
//       1:   int * t2
//       2:   t2 = t1 + 0
//       3:   *t2 = 1
//       4:   int * t3
//       5:   t3 = t1 + 1
//       6:   *t3 = 2
//       7:   int * t4
//       8:   t4 = t1 + t0
//       9:   *t4 = 5
//      10:   int * t5
//      11:   t5 = t1 + 0
//      12:   int * t6
//      13:   t6 = t1 + 1
//      14:   ret *t5 + *t6
int main(int i) {
    int a[3];
    a[0] = 1;
    a[1] = 2;
    a[i] = 5;
    return a[0] + a[1];
}
