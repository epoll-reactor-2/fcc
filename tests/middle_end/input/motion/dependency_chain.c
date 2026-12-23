//fun main():
//       0:   int t0
//       1:   t0 = 5
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   int t5
//      10:   | if t3 < 3 goto L12
//      11:   | jmp L18
//      12:   | t4 = t0 + t3
//      13:   | t1 = t4
//      14:   | t5 = t2 + t1
//      15:   | t2 = t5
//      16:   | t3 = t3 + 1
//      17:   | jmp L10
//      18:   ret t2
int main() {
    int a = 5;
    int t = 0;
    int s = 0;
    int i = 0;
    while (i < 3) {
        t = a + i;
        s = s + t;
        ++i;
    }
    return s;
}
