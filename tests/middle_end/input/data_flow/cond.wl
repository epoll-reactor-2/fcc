//fun __dont(int t0):
//       0:   int t1
//       1:   | if t0 != 0 goto L3
//       2:   | jmp L5
//       3:   | t1.1 = 1
//       4:   | jmp L6
//       5:   | t1.0 = 2
//            t1.2 = φ(t1.1, t1.0)
//       6:   ret t1.2
//fun __do(int t0):
//       0:   int t2
//       1:   t2.0 = 0
//       2:   | if t0 != 0 goto L4
//       3:   | jmp L4
//       4:   ret t2.0
//fun main():
//       0:   ret 0
int __dont(int arg) {
    int a = 0;
    int b = 0;

    if (arg) {
        a = 1;
    } else {
        a = 2;
    }

    return a;
}

int __do(int arg) {
    int a = 0;
    int b = 0;

    if (arg) {
        a = 1;
    } else {
        a = 2;
    }

    return b;
}

int main() {
    return 0;
}