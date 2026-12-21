//fun main(int t0):
//       0:   int t1
//       1:   t1 = 1
//       2:   | if t0 != 0 goto L4
//       3:   | jmp L6
//       4:   | ret t1
//       5:   | jmp L7
//       6:   | ret t1
//       7:   ret 0
int main(int arg) {
    int r = 1;
    if (arg) {
        return r;
    } else {
        return r;
    }
    return 0;
}
