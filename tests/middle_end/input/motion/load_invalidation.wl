//fun main():
//       0:   int t0
//       1:   t0.0 = 10
//       2:   int * t1
//       3:   t1.0 = &t0.0
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//       7:   t3.0 = 0
//       8:   int t4
//      12:   int t5
//      14:   int t6
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.1 = φ(t3.0, t3.2)
//            | t2.1 = φ(t2.0, t2.2)
//            | t1.1 = φ(t1.0, t1.2)
//       9:   | t4.1 = t3.1 < 10
//      10:   | if t4.1 != 0 goto L13
//      11:   | jmp L20
//      13:   | t5.1 = *t1.1
//      15:   | t6.1 = t2.1 + t5.1
//      16:   | t2.2 = t6.1
//      17:   | *t1.2 = t3.1
//      18:   | t3.2 = t3.1 + 1
//      19:   | jmp L9
//      20:   ret t2.1
int main() {
    int a = 10;
    int *p = &a;
    int result = 0;

    for (int i = 0; i < 10; ++i) {
        int x = *p;
        result = result + x;
        *p = i;
    }

    return result;
}
