//fun f(int t0):
//       0:   int t1[3]
//       1:   int * t2
//       2:   int * t3
//       3:   int * t4
//       4:   int * t5
//       5:   int t6
//       6:   int t7
//       7:   int * t8
//       8:   t2 = t1 + 0
//       9:   *t2 = 1
//      10:   t3 = t1 + 1
//      11:   *t3 = 2
//      12:   t4 = t1 + 2
//      13:   *t4 = 3
//      14:   | if t0 != 0 goto L16
//      15:   | jmp L18
//      16:   | t5 = t1 + 1
//      17:   | *t5 = 100
//      18:   t6 = 0
//      19:   t7 = 0
//      20:   | if t7 < 3 goto L22
//      21:   | jmp L26
//      22:   | t8 = t1 + t7
//      23:   | t6 = t6 + *t8
//      24:   | t7 = t7 + 1
//      25:   | jmp L20
//      26:   ret t6
//fun main():
//       0:   int t0
//       1:   t0 = call f(1)
//       2:   ret t0
int f(int x) {
    int mem[3];
    mem[0] = 1;
    mem[1] = 2;
    mem[2] = 3;

    if (x) {
        mem[1] = 100;
    }

    int sum = 0;
    for (int i = 0; i < 3; ++i) {
        sum += mem[i];
    }
    return sum;
}

int main() {
    return f(1);
}
