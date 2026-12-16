//fun run(int t0):
//       0:   int t1
//       1:   int t4
//       2:   t1 = 100
//       3:   t4 = 0
//       4:   | if t4 < t0 goto L6
//       5:   | jmp L9
//       6:   | t1 = 200
//       7:   | t4 = t4 + 1
//       8:   | jmp L4
//       9:   ret t1
//fun main():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   t1 = call run(0)
//       4:   t2 = call run(3)
//       5:   t0 = t1 + t2
//       6:   ret t0
int run(int n) {
    int t = 100;
    int a = 10;
    int b = 20;
    int i = 0;
    while (i < n) {
        t = a * b;
        i++;
    }
    return t;
}

int main() {
    return run(0) + run(3);
}
