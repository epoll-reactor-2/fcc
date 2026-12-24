//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//            | t1.0 = φ(t1.undef, t1.2)
//            | t0.1 = φ(t0.0, t0.2)
//       2:   | if t0.1 < 10 goto L4
//       3:   | jmp L9
//       4:   | int t1
//       5:   | t1.1 = t0.1
//       6:   | t1.2 = t1.1 + 1
//       7:   | t0.2 = t0.1 + 1
//       8:   | jmp L2
//       9:   ret t0.1
int main() {
    int i = 0;
    while (i < 10) {
        int j = i;
        ++j;
        ++i;
    }
    return i;
}