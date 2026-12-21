//fun main():
//       0:   int t0
//       1:   t0 = 3
//       2:   int t1
//       3:   t1 = 9
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   int t5
//      10:   int t6
//      11:   t6 = t0 * t1
//      12:   t5 = t6
//      13:   int t7
//      14:   | t4 = t3 < 2
//      15:   | if t4 != 0 goto L17
//      16:   | jmp L21
//      17:   | t7 = t2 + t5
//      18:   | t2 = t7
//      19:   | t3 = t3 + 1
//      20:   | jmp L14
//      21:   ret t2
int main() {
    int a = 3;
    int b = 9;
    int s = 0;
    int i = 0;
    while (i < 2) {
        int t = a * b;
        s = s + t;
        ++i;
    }
    return s;
}
