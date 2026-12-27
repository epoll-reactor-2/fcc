//fun main():
//       0:   | int t0
//       1:   | t0 = 1 + 2
//       2:   | int t1
//       3:   | t1 = t0 + 3
//       4:   | if t1 != 0 goto L6
//       5:   | jmp L7
//       6:   | ret 1
//       7:   ret 2
int main() {
    if (1 + 2 + 3) {
        return 1;
    }
    return 2;
}