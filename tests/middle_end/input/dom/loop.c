//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   | if t1 < 2 goto L6
//       5:   | jmp L9
//       6:   | t0 = t0 + 1
//       7:   | t1 = t1 + 1
//       8:   | jmp L4
//       9:   ret t0
//--------
//idom(0) = 0
//idom(1) = 0
//idom(2) = 1
//idom(3) = 2
//idom(4) = 3
//idom(5) = 4
//idom(6) = 4
//idom(7) = 6
//idom(8) = 7
//idom(9) = 5
int main() {
    int r = 0;
    for (int i = 0; i < 2; ++i) {
        ++r;
    }
    return r;
}