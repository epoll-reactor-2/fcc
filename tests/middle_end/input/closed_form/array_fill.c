//fun main():
//       0:   int t0[4]
//       1:   int t1
//       2:   t1 = 0
//       3:   int * t2
//       4:   int t3
//       5:   t2 = t0 + 0
//       6:   *t2 = 0
//       7:   t2 = t0 + 1
//       8:   *t2 = 1
//       9:   t2 = t0 + 2
//      10:   *t2 = 4
//      11:   t2 = t0 + 3
//      12:   *t2 = 9
//      13:   int t4
//      14:   int * t5
//      15:   t5 = t0 + 2
//      16:   int * t6
//      17:   t6 = t0 + 3
//      18:   t4 = *t5 + *t6
//      19:   ret t4
int main() {
    int mem[4];

    for (int i = 0; i < 4; ++i) {
        mem[i] = i * i;
    }

    return mem[2] + mem[3];
}
