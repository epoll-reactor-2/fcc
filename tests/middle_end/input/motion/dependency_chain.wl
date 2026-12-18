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
//      10:   int t6
//      11:   | t4 = t3 < 3
//      12:   | if t4 != 0 goto L14
//      13:   | jmp L20
//      14:   | t5 = t0 + t3
//      15:   | t1 = t5
//      16:   | t6 = t2 + t1
//      17:   | t2 = t6
//      18:   | t3 = t3 + 1
//      19:   | jmp L11
//      20:   ret t2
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
