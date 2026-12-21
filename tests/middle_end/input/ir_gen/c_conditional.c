//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 2
//       4:   int t2
//       5:   int t3
//       6:   | int t4
//       7:   | t4 = t0 < t1
//       8:   | if t4 != 0 goto L10
//       9:   | jmp L14
//      10:   | int t5
//      11:   | t5 = 0 - t0
//      12:   | t3 = t5
//      13:   | jmp L17
//      14:   | int t6
//      15:   | t6 = t1 ^ -1
//      16:   | t3 = t6
//      17:   t2 = t3
//      18:   int t7
//      19:   t7 = t2 == 0
//      20:   ret t7
int main() {
    int a = 1;
    int b = 2;
    int c = a < b ? -a : ~b;
    return !c;
}
