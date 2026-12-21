//fun main():
//       0:   int t0
//       1:   t0 = 3
//       2:   int t1
//       3:   t1 = 4
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   t4 = 0
//      10:   int t5
//      11:   int t6
//      12:   t6 = t0 * t1
//      13:   t2 = t6
//      14:   int t7
//      15:   | t5 = t4 < 10
//      16:   | if t5 != 0 goto L18
//      17:   | jmp L22
//      18:   | t7 = t3 + t2
//      19:   | t3 = t7
//      20:   | t4 = t4 + 1
//      21:   | jmp L15
//      22:   ret t3
int main() {
    int a = 3;
    int b = 4;
    int t = 0;
    int s = 0;
    int i = 0;
    while (i < 10) {
        t = a * b;
        s = s + t;
        ++i;
    }
    return s;
}
