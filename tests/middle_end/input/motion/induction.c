//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   int t3
//       6:   | if t1 < 100 goto L8
//       7:   | jmp L13
//       8:   | t2 = t1 * 2
//       9:   | t3 = t2 + 10
//      10:   | t0 = t0 + t3
//      11:   | t1 = t1 + 1
//      12:   | jmp L6
//      13:   ret t0
int main() {
    int result = 0;

    for (int i = 0; i < 100; ++i) {
        int x = i * 2;
        int y = x + 10;
        result += y;
    }

    return result;
}
