//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   int t3
//       6:   int t4
//       7:   int t5
//       8:   int t6
//       9:   | t2 = t1 < 100
//      10:   | if t2 != 0 goto L12
//      11:   | jmp L19
//      12:   | t4 = t1 * 2
//      13:   | t3 = t4
//      14:   | t6 = t3 + 10
//      15:   | t5 = t6
//      16:   | t0 = t0 + t5
//      17:   | t1 = t1 + 1
//      18:   | jmp L9
//      19:   ret t0
int main() {
    int result = 0;

    for (int i = 0; i < 100; ++i) {
        int x = i * 2;
        int y = x + 10;
        result += y;
    }

    return result;
}
