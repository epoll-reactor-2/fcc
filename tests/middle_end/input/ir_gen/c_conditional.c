//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 2
//       4:   int t2
//       5:   int t3
//       6:   | if t0 < t1 goto L8
//       7:   | jmp L10
//       8:   | t3 = 0 - t0
//       9:   | jmp L11
//      10:   | t3 = t1 ^ -1
//      11:   t2 = t3
//      12:   ret t2 == 0
int main() {
    int a = 1;
    int b = 2;
    int c = a < b ? -a : ~b;
    return !c;
}
