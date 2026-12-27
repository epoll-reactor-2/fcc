//fun main():
//       0:   int t0
//       1:   t0 = 6
//       2:   int t1
//       3:   t1 = 7
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   t4 = 0
//      10:   | if t4 < 5 goto L12
//      11:   | jmp L18
//      12:   | | if t4 < 2 goto L14
//      13:   | | jmp L16
//      14:   | | t2 = t0 * t1
//      15:   | | t3 = t3 + t2
//      16:   | t4 = t4 + 1
//      17:   | jmp L10
//      18:   ret t3
int main() {
    int a = 6;
    int b = 7;
    int t = 0;
    int s = 0;
    int i = 0;
    while (i < 5) {
        if (i < 2) {
            t = a * b;
            s = s + t;
        }
        ++i;
    }
    return s;
}
