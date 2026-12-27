//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 100
//       4:   int t2
//       5:   t2 = 10
//       6:   int t3
//       7:   t3 = 20
//       8:   | if t0 < 0 goto L10
//       9:   | jmp L13
//      10:   | t1 = t2 * t3
//      11:   | t0 = t0 + 1
//      12:   | jmp L8
//      13:   ret t1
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
