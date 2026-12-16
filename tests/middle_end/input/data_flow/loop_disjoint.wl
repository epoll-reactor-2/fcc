//fun __do():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//       4:   int t2
//       5:   t2.0 = 0
//            | t1.1 = φ(t1.0, t1.2)
//       6:   | if t0.0 != 0 goto L8
//       7:   | jmp L10
//       8:   | t1.2 = t1.1 + 1
//       9:   | jmp L6
//            | t0.1 = φ(t0.0, t0.4)
//      10:   | if t1.1 != 0 goto L12
//      11:   | jmp L14
//      12:   | t0.4 = t0.1 + 1
//      13:   | jmp L10
//            | t0.2 = φ(t0.1, t0.3)
//      14:   | if t2.0 != 0 goto L16
//      15:   | jmp L18
//      16:   | t0.3 = t0.2 + 1
//      17:   | jmp L14
//      18:   int t3
//      19:   t3.0 = t0.2 + t1.1
//      20:   ret t3.0
//fun __dont():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//       4:   int t2
//       5:   t2.0 = 0
//            | t0.1 = φ(t0.0, t0.2)
//       6:   | if t0.1 != 0 goto L8
//       7:   | jmp L10
//       8:   | t0.2 = t0.1 + 1
//       9:   | jmp L6
//            | t1.1 = φ(t1.0, t1.2)
//      10:   | if t1.1 != 0 goto L12
//      11:   | jmp L14
//      12:   | t1.2 = t1.1 + 1
//      13:   | jmp L10
//            | t2.1 = φ(t2.0, t2.2)
//      14:   | if t2.1 != 0 goto L16
//      15:   | jmp L18
//      16:   | t2.2 = t2.1 + 1
//      17:   | jmp L14
//      18:   int t3
//      19:   t3.0 = t0.1 + t1.1
//      20:   ret t3.0
//fun main():
//       0:   ret 0
int __do() {
    int i = 0;
    int j = 0;
    int k = 0;

    while (i) { ++j; }
    while (j) { ++i; }
    while (k) { ++i; }

    return i + j;
}

int __dont() {
    int i = 0;
    int j = 0;
    int k = 0;

    while (i) { ++i; }
    while (j) { ++j; }
    while (k) { ++k; }

    return i + j;
}

int main() {
    return 0;
}