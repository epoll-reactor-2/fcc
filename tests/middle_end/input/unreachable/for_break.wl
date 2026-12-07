//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | int t2
//       5:   | t2 = t1 < 10
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L13
//       8:   | t0 = t0 + 1
//       9:   | jmp L13
//      13:   ret t0
int main() {
    int a = 0;
    for (int i = 0; i < 10; ++i) {
        ++a;
        break;
        --a;
    }
    return a;
}
