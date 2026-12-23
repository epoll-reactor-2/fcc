//fun main():
//       0:   int t0
//       1:   t0 = 1000
//       2:   | t0 = t0 >> 1
//       3:   | if t0 != 0 goto L5
//       4:   | jmp L7
//       5:   | t0 = t0 - 1
//       6:   | jmp L2
//       7:   ret t0
int main() {
    int r = 1000;
    while (r >>= 1) {
        --r;
    }
    return r;
}