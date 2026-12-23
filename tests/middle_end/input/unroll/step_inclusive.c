//fun main():
//       0:   int t4
//       1:   int t3
//       2:   int t2
//       3:   int t0
//       4:   t0 = 0
//       5:   int t1
//       6:   t1 = 1
//       7:   | if t1 <= 20 goto L9
//       8:   | jmp L14
//       9:   | t2 = t1 * 7
//      10:   | t3 = t2 + 63
//      11:   | t4 = -7 + t3
//      12:   | t0 = t0 + t4
//      13:   | t1 = t1 + 21
//      14:   ret t0
int main() {
    int s = 0;
    for (int i = 1; i <= 20; i += 3) {
        s += i;
        s -= 1;
    }
    return s;
}
