//fun main():
//       0:   int t0[4]
//       1:   int * t1
//       2:   t1 = t0 + 0
//       3:   *t1 = 1
//       4:   int * t2
//       5:   t2 = t0 + 1
//       6:   *t2 = 2
//       7:   int * t3
//       8:   t3 = t0 + 2
//       9:   *t3 = 3
//      10:   int * t4
//      11:   t4 = t0 + 3
//      12:   *t4 = 4
//      13:   int t5
//      14:   t5 = 1
//      15:   int t6
//      16:   int * t7
//      17:   int t8
//      18:   int * t9
//      19:   int t10
//      20:   int * t11
//      21:   t7 = t0 + 1
//      22:   *t7 = 3
//      23:   t7 = t0 + 2
//      24:   *t7 = 6
//      25:   t7 = t0 + 3
//      26:   *t7 = 10
//      27:   int * t12
//      28:   t12 = t0 + 3
//      29:   ret *t12
int main() {
    int mem[4];
    mem[0] = 1;
    mem[1] = 2;
    mem[2] = 3;
    mem[3] = 4;

    for (int i = 1; i < 4; ++i) {
        mem[i] = mem[i] + mem[i - 1];
    }
    return mem[3];
}
