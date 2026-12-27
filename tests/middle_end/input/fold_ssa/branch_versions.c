//fun main():
//       0:   int t0
//       1:   t0 = 2
//       2:   int t1
//       3:   t1 = 3
//       4:   | jmp L6
//       5:   | t0 = 50
//       6:   int t2
//       7:   t2 = t0 * 6
//       8:   ret t2
int main() {
    int a = 2;
    int b = a + 1;
    if (b > 100) {
        a = 50;
    }
    int c = a * 6;
    return c;
}
