//fun main():
//       0:   int t0[2]
//       1:   int * t1
//       2:   t1.0 = t0 + 0
//       3:   int * t2
//       4:   t2.0 = t0 + 1
//       5:   int t3
//       6:   int * t4
//       7:   t4.0 = t0 + 0
//       8:   int * t5
//       9:   t5.0 = t0 + 1
//      10:   t3.0 = 3
//      11:   ret 3
int main() {
    int mem[2];
    mem[0] = 1;
    mem[1] = 2;
    return mem[0] + mem[1];
}
