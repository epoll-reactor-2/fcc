//fun main():
//       0:   int t0[3]
//       1:   int t1
//       2:   t1 = 0
//       3:   int t2
//       4:   int t3
//       5:   int t4
//       6:   t4 = t1
//       7:   t1 = t1 + 1
//       8:   int * t5
//       9:   t5 = t0 + t4
//      10:   *t5 = 1
//      11:   int * t6
//      12:   t6 = t0 + t1
//      13:   *t6 = *t6 + 2
//      14:   t3 = t1
//      15:   t2 = t3
//      16:   int t7
//      17:   int t8
//      18:   t8 = t2 + t3
//      19:   int t9
//      20:   t9 = t1
//      21:   t1 = t1 + 1
//      22:   t7 = t8 + t9
//      23:   ret t7
int main() {
    int arr[3];
    int i = 0;
    int a;
    int b;
    arr[i++] = 1;
    arr[i] += 2;
    a = b = i;
    return a + b + i++;
}
