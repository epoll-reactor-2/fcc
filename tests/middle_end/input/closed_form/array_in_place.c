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
//      15:   int * t6
//      16:   int t7
//      17:   int * t8
//      18:   int t9
//      19:   int * t10
//      20:   t6 = t0 + 1
//      21:   *t6 = 3
//      22:   t6 = t0 + 2
//      23:   *t6 = 6
//      24:   t6 = t0 + 3
//      25:   *t6 = 10
//      26:   int * t11
//      27:   t11 = t0 + 3
//      28:   ret *t11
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
