//fun main(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   int t2
//       3:   t2 = 7
//       4:   | int t3
//       5:   | t3 = t0 > 0
//       6:   | if t3 != 0 goto L8
//       7:   | jmp L11
//       8:   | int t4
//       9:   | t4 = 7 / 0
//      10:   | ret t4
//      11:   int t5
//      12:   t5 = t2 % 3
//      13:   ret t5
int main(int a) {
    int z = 0;
    int k = 7;
    if (a > 0) {
        return k / z;
    }
    return k % 3;
}
