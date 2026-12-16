//fun main():
//       0:   int t0[4]
//       1:   int * t1
//       2:   int * t2
//       3:   int * t3
//       4:   int * t4
//       5:   int t9
//       6:   int t10
//       7:   int t13
//       8:   int * t14
//       9:   int t15
//      10:   int * t16
//      11:   t1 = t0 + 0
//      12:   *t1 = 3
//      13:   t2 = t0 + 1
//      14:   *t2 = 5
//      15:   t3 = t0 + 2
//      16:   *t3 = 7
//      17:   t4 = t0 + 3
//      18:   *t4 = 11
//      19:   t9 = 0
//      20:   t10 = 0
//      21:   | if t10 < 4 goto L23
//      22:   | jmp L28
//      23:   | t14 = t0 + t10
//      24:   | t13 = *t14 * 2
//      25:   | t9 = t9 + t13
//      26:   | t10 = t10 + 1
//      27:   | jmp L21
//      28:   t16 = t0 + 3
//      29:   t15 = t9 + *t16
//      30:   ret t15
int main() {
    int w[4];
    w[0] = 3;
    w[1] = 5;
    w[2] = 7;
    w[3] = 11;
    int scale = w[1] - w[0];
    int r = 0;
    for (int i = 0; i < 4; ++i) {
        r = r + w[i] * scale;
    }
    return r + w[3];
}
