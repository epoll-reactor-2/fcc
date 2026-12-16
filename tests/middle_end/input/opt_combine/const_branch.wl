//fun main():
//       0:   int t2
//       1:   int t6
//       2:   | t2 = 11
//       3:   t6 = 0
//       4:   | if t6 < 5 goto L6
//       5:   | jmp L9
//       6:   | t2 = t2 + 10
//       7:   | t6 = t6 + 1
//       8:   | jmp L4
//       9:   ret t2
int main() {
    int debug = 0;
    int x = 10;
    int r = 0;
    if (debug != 0) {
        r = x * 100;
    } else {
        r = x + 1;
    }
    for (int i = 0; i < 5; ++i) {
        if (debug != 0) {
            r = r + 1000;
        }
        r = r + x;
    }
    return r;
}
