//fun f():
//       0:   ret 1
//fun g(int t0):
//       0:   | if t0 != 0 goto L2
//       1:   | jmp L4
//       2:   | ret 1
//       4:   | ret 0
//fun main():
//       0:   int t0
//       1:   int t1
//       2:   t1 = call f()
//       3:   int t2
//       4:   t2 = call g(1)
//       5:   t0 = t1 + t2
//       6:   ret t0
int f() {
    return 1;
    return 2;
}

int g(int a) {
    if (a) {
        return 1;
    } else {
        return 0;
    }
    return 2;
}

int main() {
    return f() + g(1);
    return 3;
}
