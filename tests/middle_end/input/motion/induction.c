//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   int t3
//       6:   int t4
//       7:   int t5
//       8:   | if t1 < 100 goto L10
//       9:   | jmp L17
//      10:   | t3 = t1 * 2
//      11:   | t2 = t3
//      12:   | t5 = t2 + 10
//      13:   | t4 = t5
//      14:   | t0 = t0 + t4
//      15:   | t1 = t1 + 1
//      16:   | jmp L8
//      17:   ret t0
int main() {
    int result = 0;

    for (int i = 0; i < 100; ++i) {
        int x = i * 2;
        int y = x + 10;
        result += y;
    }

    return result;
}
