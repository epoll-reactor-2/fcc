//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t0 != 0 goto L6
//       5:   | jmp L13
//       6:   | t1 = t1 + 1
//       7:   | jmp L13
//      13:   ret t1
int main() {
    int a = 1;
    int b = 0;
    while (a) {
        ++b;
        break;
        --b;
        b = b * 2;
    }
    return b;
}
