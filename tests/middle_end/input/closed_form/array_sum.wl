//fun main():
//       0:   int t0[5]
//       1:   int * t1
//       2:   t1.0 = t0 + 0
//       3:   *t1.0 = 0
//       4:   int * t2
//       5:   t2.0 = t0 + 1
//       6:   *t2.0 = 1
//       7:   int * t3
//       8:   t3.0 = t0 + 2
//       9:   *t3.0 = 2
//      10:   int * t4
//      11:   t4.0 = t0 + 3
//      12:   *t4.0 = 3
//      13:   int * t5
//      14:   t5.0 = t0 + 4
//      15:   *t5.0 = 4
//      16:   int t6
//      17:   t6.0 = 0
//      18:   int t7
//      19:   t7.0 = 0
//      20:   int t8
//      21:   int * t9
//      22:   t6.1 = 10
//      23:   ret t6.1
int main() {
    int mem[5];
    mem[0] = 0;
    mem[1] = 1;
    mem[2] = 2;
    mem[3] = 3;
    mem[4] = 4;

    int sum = 0;
    for (int i = 0; i < 5; ++i) {
        sum += mem[i];
    }
    return sum;
}
