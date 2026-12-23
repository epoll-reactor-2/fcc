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
//       9:   t4 = t2 * t3
//      10:   | if t0 < 0 goto L12
//      11:   | jmp L15
//      12:   | t1 = t4
//      13:   | t0 = t0 + 1
//      14:   | jmp L10
//      15:   ret t1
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
