//fun main():
//       0:   int t0
//       1:   t0 = 10
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   | if t2 < 100 goto L9
//       8:   | jmp L19
//       9:   | | t3 = t2 % 2
//      10:   | | if t3 == 0 goto L12
//      11:   | | jmp L14
//      12:   | | t2 = t2 + 1
//      13:   | | jmp L17
//      14:   | int t4
//      15:   | t4 = t0 * 5
//      16:   | t1 = t1 + t4
//      17:   | t2 = t2 + 1
//      18:   | jmp L7
//      19:   ret t1
int main() {
    int a = 10;
    int result = 0;

    for (int i = 0; i < 100; ++i) {
        if (i % 2 == 0) {
            ++i;
            continue;
        }

        int x = a * 5;
        result = result + x;
    }

    return result;
}
