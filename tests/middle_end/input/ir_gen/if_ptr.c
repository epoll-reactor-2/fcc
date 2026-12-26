//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int * t1
//       3:   t1 = &t0
//       4:   | if *t1 == 1 goto L6
//       5:   | jmp L8
//       6:   | ret 1
//       7:   | jmp L9
//       8:   | ret 2
//       9:   ret 0
int main() {
    int a = 1;
    int *b = &a;
    if (*b == 1) {
        return 1;
    } else {
        return 2;
    }
}