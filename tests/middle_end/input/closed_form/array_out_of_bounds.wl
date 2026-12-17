//fun main():
//       0:   int t0[2]
//       1:   int * t1
//       2:   t1.0 = t0 + 0
//       3:   *t1.0 = 1
//       4:   int * t2
//       5:   t2.0 = t0 + 1
//       6:   *t2.0 = 2
//       7:   int t3
//       8:   t3.0 = 0
//       9:   int t4
//      10:   t4.0 = 0
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.1 = φ(t4.0, t4.2)
//            | t3.1 = φ(t3.0, t3.2)
//      11:   | int t5
//      12:   | t5.1 = t4.1 <= 2
//      13:   | if t5.1 != 0 goto L15
//      14:   | jmp L20
//      15:   | int * t6
//      16:   | t6.1 = t0 + t4.1
//      17:   | t3.2 = t3.1 + *t6.1
//      18:   | t4.2 = t4.1 + 1
//      19:   | jmp L11
//      20:   ret t3.1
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
