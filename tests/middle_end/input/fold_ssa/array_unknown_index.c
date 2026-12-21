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
//      10:   int t5
//      11:   int * t6
//      12:   t6 = t1 + 0
//      13:   int * t7
//      14:   t7 = t1 + 1
//      15:   t5 = *t6 + *t7
//      16:   ret t5
int main(int i) {
    int a[3];
    a[0] = 1;
    a[1] = 2;
    a[i] = 5;
    return a[0] + a[1];
}
