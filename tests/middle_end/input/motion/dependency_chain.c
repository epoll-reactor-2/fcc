//fun main():
//       0:   int t0
//       1:   t0 = 5
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   | if t3 < 3 goto L10
//       9:   | jmp L14
//      10:   | t1 = t0 + t3
//      11:   | t2 = t2 + t1
//      12:   | t3 = t3 + 1
//      13:   | jmp L8
//      14:   ret t2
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
