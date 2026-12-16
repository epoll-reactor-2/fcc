//fun work(int t0, int t1):
//       0:   int t2
//       1:   int t3
//       2:   int t5
//       3:   int t7
//       4:   int t9
//       5:   int t12
//       6:   t2 = 0
//       7:   t3 = 0
//       8:   t7 = t0 * t1
//       9:   t9 = t7 + 4
//      10:   | if t3 < 10 goto L12
//      11:   | jmp L21
//      12:   | t5 = 0
//      13:   | | if t5 < 10 goto L15
//      14:   | | jmp L19
//      15:   | | t12 = t9 + t5
//      16:   | | t2 = t2 + t12
//      17:   | | t5 = t5 + 1
//      18:   | | jmp L13
//      19:   | t3 = t3 + 1
//      20:   | jmp L10
//      21:   ret t2
//fun main():
//       0:   int t0
//       1:   t0 = call work(3, 4)
//       2:   ret t0
int work(int a, int b) {
    int r = 0;
    for (int i = 0; i < 10; ++i) {
        for (int j = 0; j < 10; ++j) {
            int k = a * b;
            int m = k + 4;
            r = r + m + j;
        }
    }
    return r;
}

int main() {
    return work(3, 4);
}
