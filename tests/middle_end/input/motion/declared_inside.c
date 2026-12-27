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
//       9:   t4 = t0 * t1
//      10:   | if t3 < 2 goto L12
//      11:   | jmp L15
//      12:   | t2 = t2 + t4
//      13:   | t3 = t3 + 1
//      14:   | jmp L10
//      15:   ret t2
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
