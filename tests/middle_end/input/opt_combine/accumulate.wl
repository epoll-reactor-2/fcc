//fun main():
//       0:   int t5
//       1:   int t6
//       2:   int t13
//       3:   t5 = 0
//       4:   t6 = 0
//       5:   | if t6 < 10 goto L7
//       6:   | jmp L11
//       7:   | t13 = 56 + t6
//       8:   | t5 = t5 + t13
//       9:   | t6 = t6 + 1
//      10:   | jmp L5
//      11:   ret t5
int main() {
    int base = 7;
    int scale = base * 3;
    int limit = scale - 11;
    int sum = 0;
    for (int i = 0; i < limit; ++i) {
        int offset = base + scale;
        int step = offset * 2;
        sum = sum + step + i;
    }
    if (limit > 100) {
        sum = 0;
    }
    return sum;
}
