//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 2
//       4:   int t2
//       5:   int t3
//       6:   | if t0 < t1 goto L8
//       7:   | jmp L12
//       8:   | int t4
//       9:   | t4 = 0 - t0
//      10:   | t3 = t4
//      11:   | jmp L15
//      12:   | int t5
//      13:   | t5 = t1 ^ -1
//      14:   | t3 = t5
//      15:   t2 = t3
//      16:   int t6
//      17:   t6 = t2 == 0
//      18:   ret t6
int main() {
    int a = 1;
    int b = 2;
    int c = a < b ? -a : ~b;
    return !c;
}
