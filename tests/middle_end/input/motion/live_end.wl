//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 100
//       4:   int t2
//       5:   t2 = 10
//       6:   int t3
//       7:   t3 = 20
//       8:   int t4
//       9:   int t5
//      10:   t5 = t2 * t3
//      11:   | t4 = t0 < 0
//      12:   | if t4 != 0 goto L14
//      13:   | jmp L17
//      14:   | t1 = t5
//      15:   | t0 = t0 + 1
//      16:   | jmp L11
//      17:   ret t1
int main() {
    int i = 0;
    int t = 100;
    int a = 10;
    int b = 20;

    while (i < 0) {
        t = a * b;
        i++;
    }

    return t;
}
