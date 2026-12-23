//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   | if t0 < 10 goto L4
//       3:   | jmp L8
//       4:   | int t1
//       5:   | t1 = t0
//       6:   | t1 = t1 + 1
//       7:   | jmp L2
//       8:   ret 0
int main() {
    for (int i = 0; i < 10;) {
        int j = i;
        ++j;
    }
    return 0;
}