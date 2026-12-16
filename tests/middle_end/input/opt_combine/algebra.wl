//fun f(int t0):
//       0:   int t3
//       1:   int t8
//       2:   int t9
//       3:   int t12
//       4:   t3 = t0
//       5:   t8 = 0
//       6:   t9 = 0
//       7:   t12 = t3 << 3
//       8:   | if t9 < 4 goto L10
//       9:   | jmp L13
//      10:   | t8 = t8 + t12
//      11:   | t9 = t9 + 1
//      12:   | jmp L8
//      13:   ret t8
//fun main():
//       0:   int t0
//       1:   t0 = call f(5)
//       2:   ret t0
int f(int x) {
    int zero = x - x;
    int y = x * 1 + zero;
    if (zero != 0) {
        y = y * 1000;
    }
    int s = 0;
    for (int i = 0; i < 4; ++i) {
        s = s + y * 8;
    }
    return s;
}

int main() {
    return f(5);
}
