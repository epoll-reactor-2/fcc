//fun main():
//       0:   int t0
//       1:   t0 = 2
//       2:   int t1
//       3:   int t2
//       4:   t2 = 3
//       5:   t1 = 3
//       6:   | int t3
//       7:   | t3 = 0
//       8:   | jmp L10
//       9:   | t0 = 50
//      10:   int t4
//      11:   int t5
//      12:   t5 = t0 * 6
//      13:   t4 = t5
//      14:   ret t4
int main() {
    int a = 2;
    int b = a + 1;
    if (b > 100) {
        a = 50;
    }
    int c = a * 6;
    return c;
}
