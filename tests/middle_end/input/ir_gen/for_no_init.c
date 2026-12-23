//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t0 < 10 goto L6
//       5:   | jmp L11
//       6:   | int t2
//       7:   | t2 = t0
//       8:   | t2 = t2 + 1
//       9:   | t0 = t0 + 1
//      10:   | jmp L4
//      11:   ret 0
int main() {
    int i = 0;
    int unused = 0;
    for (; i < 10; ++i) {
        int j = i;
        ++j;
    }
    return 0;
}