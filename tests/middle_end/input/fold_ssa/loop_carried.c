//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 10 goto L6
//       5:   | jmp L13
//       6:   | int t2
//       7:   | t2 = t0 + t1
//       8:   | t0 = t2
//       9:   | int t3
//      10:   | t3 = t1 + 1
//      11:   | t1 = t3
//      12:   | jmp L4
//      13:   ret t0
int main() {
    int s = 0;
    int i = 0;
    while (i < 10) {
        s = s + i;
        i = i + 1;
    }
    return s;
}
