//fun main(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   int t2
//       3:   t2 = 7
//       4:   | if t0 > 0 goto L6
//       5:   | jmp L7
//       6:   | ret 7 / 0
//       7:   ret 1
int main(int a) {
    int z = 0;
    int k = 7;
    if (a > 0) {
        return k / z;
    }
    return k % 3;
}
