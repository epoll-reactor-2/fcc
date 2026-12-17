//fun g(int t0):
//       0:   int t1
//       1:   t1 = t0 + 1
//       2:   ret t1
//fun f(int t0):
//       0:   int t1
//       1:   int t2
//       2:   int t3
//       3:   t1 = t0
//       4:   t2 = call g(t1)
//       5:   t1 = t2
//       6:   | if t0 != 0 goto L8
//       7:   | jmp L10
//       8:   | t3 = call g(t1)
//       9:   | t1 = t3
//      10:   ret t1
//fun main():
//       0:   int t0
//       1:   t0 = call f(1)
//       2:   ret t0
int g(int a) { return a + 1; }
int f(int a) {
    int r = a;
    if (1) {
        r = g(r);
        if (a) { r = g(r); }
    }
    return r;
}
int main() { return f(1); }
