//fun main():
//       0:   int t0
//       1:   int * t1
//       2:   int t2
//       3:   int t3
//       4:   int t6
//       5:   int t8
//       6:   t0 = 1
//       7:   t1 = &t0
//       8:   t2 = 0
//       9:   t3 = 0
//      10:   | if t3 < 4 goto L12
//      11:   | jmp L18
//      12:   | t6 = *t1 + t3
//      13:   | *t1 = t6
//      14:   | t8 = t2 + t0
//      15:   | t2 = t8 + 6
//      16:   | t3 = t3 + 1
//      17:   | jmp L10
//      18:   ret t2
int main() {
    int a = 1;
    int *p = &a;
    int s = 0;
    for (int i = 0; i < 4; ++i) {
        int k = 2 * 3;
        *p = *p + i;
        s = s + a + k;
    }
    return s;
}
