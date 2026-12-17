//fun main():
//       0:   int t0[4]
//       1:   int t1
//       2:   t1.0 = 0
//       3:   int t2
//       4:   int * t3
//       5:   int t4
//       6:   t3.0 = t0 + 0
//       7:   *t3.0 = 0
//       8:   t3.1 = t0 + 1
//       9:   *t3.1 = 1
//      10:   t3.2 = t0 + 2
//      11:   *t3.2 = 4
//      12:   t3.3 = t0 + 3
//      13:   *t3.3 = 9
//      14:   int t5
//      15:   int * t6
//      16:   t6.0 = t0 + 2
//      17:   int * t7
//      18:   t7.0 = t0 + 3
//      19:   t5.0 = *t6.0 + *t7.0
//      20:   ret t5.0
int main() {
    int mem[4];

    for (int i = 0; i < 4; ++i) {
        mem[i] = i * i;
    }

    return mem[2] + mem[3];
}
