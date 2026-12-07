//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 0
//       4:   | t1 = t1 + 1
//       5:   | | if t1 != 0 goto L7
//       6:   | | jmp L9
//       7:   | | jmp L11
//       9:   | t0 = t0 + 1
//      10:   | if t0 != 0 goto L4
//      11:   ret t1
int main() {
    int a = 1;
    int b = 0;
    do {
        ++b;
        if (b) {
            break;
            --b;
        }
        ++a;
    } while (a);
    return b;
}
