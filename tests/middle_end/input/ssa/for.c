//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//            | t1.1 = φ(t1.0, t1.2)
//            | t0.1 = φ(t0.0, t0.3)
//       4:   | if t1.1 < 10 goto L6
//       5:   | jmp L10
//       6:   | t0.2 = t1.1
//       7:   | t0.3 = t0.2 + 1
//       8:   | t1.2 = t1.1 + 1
//       9:   | jmp L4
//      10:   ret t0.1
int main() {
    int j = 0;
    for (int i = 0; i < 10; ++i) {
        j = i;
        ++j;
    }
    return j;
}
