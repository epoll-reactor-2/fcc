//fun main():
//       0:   int t2
//       1:   int t3
//       2:   t2 = 0
//       3:   t3 = 0
//       4:   | if t3 < 333 goto L6
//       5:   | jmp L9
//       6:   | t2 = t2 + 1110
//       7:   | t3 = t3 + 1
//       8:   | jmp L4
//       9:   ret t2
int main() {
    int a = 111;
    int b = 222;
    int r = 0;
    for (int i = 0; i < 333; ++i) {
        int acc1 = 333 + 444;
        int acc2 = a + b;
        int acc3 = acc1 + acc2;
        r += acc3;
    }
    return r;
}
