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
//      10:   t5 = t0 * t1
//      11:   t4 = t5
//      12:   int t6
//      13:   | if t3 < 2 goto L15
//      14:   | jmp L19
//      15:   | t6 = t2 + t4
//      16:   | t2 = t6
//      17:   | t3 = t3 + 1
//      18:   | jmp L13
//      19:   ret t2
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
