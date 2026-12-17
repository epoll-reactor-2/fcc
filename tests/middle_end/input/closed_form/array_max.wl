//fun main():
//       0:   int t0[4]
//       1:   int * t1
//       2:   t1.0 = t0 + 0
//       3:   *t1.0 = 4
//       4:   int * t2
//       5:   t2.0 = t0 + 1
//       6:   *t2.0 = 17
//       7:   int * t3
//       8:   t3.0 = t0 + 2
//       9:   *t3.0 = -3
//      10:   int * t4
//      11:   t4.0 = t0 + 3
//      12:   *t4.0 = 9
//      13:   int t5
//      14:   t5.0 = 0
//      15:   int t6
//      16:   t6.0 = 0
//      17:   int t7
//      18:   int t8
//      19:   int * t9
//      20:   int * t10
//      21:   t5.1 = 17
//      22:   ret t5.1
int main() {
    int mem[4];
    mem[0] = 4;
    mem[1] = 17;
    mem[2] = -3;
    mem[3] = 9;

    int max = 0;
    for (int i = 0; i < 4; ++i) {
        if (mem[i] > max) {
            max = mem[i];
        }
    }
    return max;
}
