//fun main():
//       0:   int t0[2]
//       1:   int * t1
//       2:   t1 = t0 + 0
//       3:   *t1 = 1
//       4:   int * t2
//       5:   t2 = t0 + 1
//       6:   *t2 = 0
//       7:   int * t3
//       8:   t3 = t0 + 0
//       9:   int * t4
//      10:   t4 = t0 + 1
//      11:   ret *t3 + *t4
int main() {
    int mem_1[2];
    mem_1[0] = 1;
    mem_1[1] = 0;
    return mem_1[0] + mem_1[1];
}