//fun main():
//       0:   int t0
//       1:   t0 = 2
//       2:   int t1
//       3:   t1 = 3
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   t4 = 0
//      10:   int t5
//      11:   t5 = 0
//      12:   t2 = t0 + t1
//      13:   t3 = t2 * t0
//      14:   | if t5 < 4 goto L16
//      15:   | jmp L19
//      16:   | t4 = t4 + t3
//      17:   | t5 = t5 + 1
//      18:   | jmp L14
//      19:   ret t4
int main() {
    int a = 2;
    int b = 3;
    int x = 0;
    int y = 0;
    int s = 0;
    int i = 0;
    while (i < 4) {
        x = a + b;
        y = x * a;
        s = s + y;
        ++i;
    }
    return s;
}
