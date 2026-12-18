//fun main():
//       0:   int t0[2]
//       1:   int * t1
//       2:   t1 = t0 + 0
//       3:   *t1 = 1
//       4:   int * t2
//       5:   t2 = t0 + 1
//       6:   *t2 = 2
//       7:   int * t3
//       8:   t3 = t0
//       9:   int * t4
//      10:   t4 = t3
//      11:   int t5
//      12:   t5 = 0
//      13:   int t6
//      14:   int t7
//      15:   t4 = t0 + 0
//      16:   *t4 = 7
//      17:   t4 = t0 + 0
//      18:   int t8
//      19:   t8 = *t3 + *t4
//      20:   ret t8
int main() {
    int mem[2];
    mem[0] = 1;
    mem[1] = 2;

    int *p = mem;
    int *q = p;
    for (int i = 0; i < 4; ++i) {
        *q = *q + i;
    }
    return *p + *q;
}
