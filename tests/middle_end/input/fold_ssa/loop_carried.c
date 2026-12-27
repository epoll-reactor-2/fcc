//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 10 goto L6
//       5:   | jmp L9
//       6:   | t0 = t0 + t1
//       7:   | t1 = t1 + 1
//       8:   | jmp L4
//       9:   ret t0
int main() {
    int s = 0;
    int i = 0;
    while (i < 10) {
        s = s + i;
        i = i + 1;
    }
    return s;
}
