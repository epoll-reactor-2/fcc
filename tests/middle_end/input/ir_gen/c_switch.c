//fun f(int t0):
//       0:   int t1
//       1:   t1 = 0
//       2:   int t2
//       3:   t2 = t0
//       4:   if t2 == 1 goto L7
//       5:   if t2 == 2 goto L9
//       6:   jmp L10
//       7:   | t1 = 10
//       8:   | jmp L13
//       9:   | t1 = 20
//      10:   | int t3
//      11:   | t3 = t1 + 1
//      12:   | t1 = t3
//      13:   ret t1
//fun main():
//       0:   int t0
//       1:   t0 = call f(2)
//       2:   ret t0
int f(int x) {
    int r = 0;
    switch (x) {
    case 1:
        r = 10;
        break;
    case 2:
        r = 20;
    default:
        r = r + 1;
    }
    return r;
}

int main() {
    return f(2);
}
