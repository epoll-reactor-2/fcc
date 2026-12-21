//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | int t2
//       5:   | t2 = t1 < 4
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L19
//       8:   | int t3
//       9:   | t3 = 10
//      10:   | int t4
//      11:   | int t5
//      12:   | t5 = 15
//      13:   | t4 = 15
//      14:   | int t6
//      15:   | t6 = t0 + 15
//      16:   | t0 = t6
//      17:   | t1 = t1 + 1
//      18:   | jmp L4
//      19:   ret t0
int main() {
    int r = 0;
    for (int i = 0; i < 4; ++i) {
        int k = 10;
        int m = k + 5;
        r = r + m;
    }
    return r;
}
