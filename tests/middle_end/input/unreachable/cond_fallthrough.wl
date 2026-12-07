//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t0 != 0 goto L6
//       5:   | jmp L8
//       6:   | ret 1
//       8:   t1 = 3
//       9:   ret t1
int main() {
    int a = 1;
    int b = 0;
    if (a) {
        return 1;
        b = 2;
    }
    b = 3;
    return b;
}
