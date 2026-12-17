//fun f(int t0):
//       0:   int t1[3]
//       1:   int * t2
//       2:   t2.0 = t1 + 0
//       3:   *t2.0 = 1
//       4:   int * t3
//       5:   t3.0 = t1 + 1
//       6:   *t3.0 = 2
//       7:   int * t4
//       8:   t4.0 = t1 + 2
//       9:   *t4.0 = 3
//      10:   | if t0 != 0 goto L12
//      11:   | jmp L15
//      12:   | int * t5
//      13:   | t5.0 = t1 + 1
//      14:   | *t5.0 = 100
//            t5.1 = φ(t5.undef, t5.0)
//      15:   int t6
//      16:   t6.0 = 0
//      17:   int t7
//      18:   t7.0 = 0
//            | t9.0 = φ(t9.undef, t9.1)
//            | t8.0 = φ(t8.undef, t8.1)
//            | t7.1 = φ(t7.0, t7.2)
//            | t6.1 = φ(t6.0, t6.2)
//      19:   | int t8
//      20:   | t8.1 = t7.1 < 3
//      21:   | if t8.1 != 0 goto L23
//      22:   | jmp L28
//      23:   | int * t9
//      24:   | t9.1 = t1 + t7.1
//      25:   | t6.2 = t6.1 + *t9.1
//      26:   | t7.2 = t7.1 + 1
//      27:   | jmp L19
//      28:   ret t6.1
//fun main():
//       0:   int t0
//       1:   t0.0 = call f(1)
//       2:   ret t0.0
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
