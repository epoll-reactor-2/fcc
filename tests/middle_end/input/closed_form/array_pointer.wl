//fun main():
//       0:   int t0[2]
//       1:   int * t1
//       2:   t1.0 = t0 + 0
//       3:   *t1.0 = 1
//       4:   int * t2
//       5:   t2.0 = t0 + 1
//       6:   *t2.0 = 2
//       7:   int * t3
//       8:   t3.0 = t0
//       9:   int * t4
//      10:   t4.0 = t3.0
//      11:   int t5
//      12:   t5.0 = 0
//      13:   int t6
//      14:   int t7
//      15:   t4.1 = t0 + 0
//      16:   *t4.1 = 7
//      17:   t4.2 = t0 + 0
//      18:   int t8
//      19:   t8.0 = *t3.0 + *t4.2
//      20:   ret t8.0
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
