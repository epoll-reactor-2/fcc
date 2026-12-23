//fun main(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   int t2
//       3:   t2 = 7
//       4:   | if t0 > 0 goto L6
//       5:   | jmp L9
//       6:   | int t3
//       7:   | t3 = 7 / 0
//       8:   | ret t3
//       9:   int t4
//      10:   t4 = t2 % 3
//      11:   ret t4
int main(int a) {
    int z = 0;
    int k = 7;
    if (a > 0) {
        return k / z;
    }
    return k % 3;
}
