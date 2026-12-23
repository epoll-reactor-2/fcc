//fun fib(int t0):
//       0:   int t1
//       1:   int t2
//       2:   int t3
//       3:   int t4
//       4:   t1 = 0
//       5:   t2 = 1
//       6:   t3 = 0
//       7:   | if t3 < t0 goto L9
//       8:   | jmp L14
//       9:   | t4 = t1 + t2
//      10:   | t1 = t2
//      11:   | t2 = t4
//      12:   | t3 = t3 + 1
//      13:   | jmp L7
//      14:   ret t1
//fun main():
//       0:   int t0
//       1:   t0 = call fib(20)
//       2:   ret t0
int fib(int n) {
    int a = 0;
    int b = 1;
    for (int i = 0; i < n; ++i) {
        int c = a + b;
        a = b;
        b = c;
    }
    return a;
}

int main() {
    return fib(20);
}
