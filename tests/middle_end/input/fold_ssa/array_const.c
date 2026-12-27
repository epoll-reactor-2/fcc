//fun main():
//       0:   int t0[2]
//       1:   int * t1
//       2:   t1 = t0 + 0
//       3:   int * t2
//       4:   t2 = t0 + 1
//       5:   int * t3
//       6:   t3 = t0 + 0
//       7:   int * t4
//       8:   t4 = t0 + 1
//       9:   ret 3
int main() {
    int mem[2];
    mem[0] = 1;
    mem[1] = 2;
    return mem[0] + mem[1];
}
