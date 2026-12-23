//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 4 goto L6
//       5:   | jmp L17
//       6:   | int t2
//       7:   | t2 = 10
//       8:   | int t3
//       9:   | int t4
//      10:   | t4 = 15
//      11:   | t3 = 15
//      12:   | int t5
//      13:   | t5 = t0 + 15
//      14:   | t0 = t5
//      15:   | t1 = t1 + 1
//      16:   | jmp L4
//      17:   ret t0
int main() {
    int r = 0;
    for (int i = 0; i < 4; ++i) {
        int k = 10;
        int m = k + 5;
        r = r + m;
    }
    return r;
}
