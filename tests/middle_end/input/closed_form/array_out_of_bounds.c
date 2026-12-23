//fun main():
//       0:   int t0[2]
//       1:   int * t1
//       2:   t1 = t0 + 0
//       3:   *t1 = 1
//       4:   int * t2
//       5:   t2 = t0 + 1
//       6:   *t2 = 2
//       7:   int t3
//       8:   t3 = 0
//       9:   int t4
//      10:   t4 = 0
//      11:   | if t4 <= 2 goto L13
//      12:   | jmp L18
//      13:   | int * t5
//      14:   | t5 = t0 + t4
//      15:   | t3 = t3 + *t5
//      16:   | t4 = t4 + 1
//      17:   | jmp L11
//      18:   ret t3
int main() {
    int mem[2];
    mem[0] = 1;
    mem[1] = 2;

    int sum = 0;
    for (int i = 0; i <= 2; ++i) {
        sum += mem[i];
    }
    return sum;
}
