//fun f(int t0):
//       0:   int t1
//       1:   t1.0 = t0 + 1
//       2:   ret t1.0
//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//            | t3.0 = φ(t3.undef, t3.1)
//            | t2.0 = φ(t2.undef, t2.1)
//            | t1.1 = φ(t1.0, t1.2)
//            | t0.1 = φ(t0.0, t0.5)
//       4:   | int t2
//       5:   | t2.1 = t1.1 < 4
//       6:   | if t2.1 != 0 goto L8
//       7:   | jmp L15
//       8:   | | int t3
//       9:   | | t3.1 = t1.1 > 1
//      10:   | | if t3.1 != 0 goto L12
//      11:   | | jmp L13
//      12:   | | t0.4 = t0.1 + t1.1
//            | t0.5 = φ(t0.1, t0.4)
//      13:   | t1.2 = t1.1 + 1
//      14:   | jmp L4
//      15:   int t4
//      16:   t4.0 = 0
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.1 = φ(t4.0, t4.2)
//            | t0.2 = φ(t0.1, t0.3)
//      17:   | int t5
//      18:   | t5.1 = t4.1 < 4
//      19:   | if t5.1 != 0 goto L21
//      20:   | jmp L26
//      21:   | int t6
//      22:   | t6.1 = call f(t4.1)
//      23:   | t0.3 = t0.2 + t6.1
//      24:   | t4.2 = t4.1 + 1
//      25:   | jmp L17
//      26:   ret t0.2
int f(int x) {
    return x + 1;
}

int main() {
    int r = 0;
    for (int i = 0; i < 4; ++i) {
        if (i > 1) {
            r += i;
        }
    }
    for (int j = 0; j < 4; ++j) {
        r += f(j);
    }
    return r;
}
