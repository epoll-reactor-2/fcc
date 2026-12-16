//fun sum(int t0, int t1):
//       0:   int t14
//       1:   int t11
//       2:   int t10
//       3:   int t9
//       4:   int t8
//       5:   int t7
//       6:   int t6
//       7:   int t5
//       8:   int t4
//       9:   int t2
//      10:   t2 = 0
//      11:   | if 0 < t0 goto L13
//      12:   | jmp L23
//      13:   | t4 = t0
//      14:   | t5 = t1 * t4
//      15:   | t6 = t4 - 1
//      16:   | t7 = t4 >> 1
//      17:   | t8 = t7 * t6
//      18:   | t9 = t4 & 1
//      19:   | t10 = t6 >> 1
//      20:   | t11 = t9 * t10
//      21:   | t14 = t8 + t11
//      22:   | t2 = t5 + t14
//      23:   ret t2
//fun main():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   t1 = call sum(0, 7)
//       4:   t2 = call sum(1000, 3)
//       5:   t0 = t1 + t2
//       6:   ret t0
int sum(int n, int k) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        r += k;
        r += i;
    }
    return r;
}

int main() {
    return sum(0, 7) + sum(1000, 3);
}
