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
//      11:   t5 = t0 * t1
//      12:   t2 = t5
//      13:   int t6
//      14:   | if t4 < 10 goto L16
//      15:   | jmp L20
//      16:   | t6 = t3 + t2
//      17:   | t3 = t6
//      18:   | t4 = t4 + 1
//      19:   | jmp L14
//      20:   ret t3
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
