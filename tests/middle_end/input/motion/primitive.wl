//fun main():
//       0:   int t0
//       1:   t0.0 = 1
//       4:   t0.2 = 2
//            | t0.1 = φ(t0.0, t0.2)
//       2:   | if 1 != 0 goto L5
//       3:   | jmp L6
//       5:   | jmp L2
//       6:   ret 0
int main() {
    int out = 1;
    while (1) {
        out = 2;
    }
    return 0;
}
