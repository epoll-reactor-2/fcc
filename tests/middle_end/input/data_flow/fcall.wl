//fun f():
//       0:   ret 0
//fun main():
//       0:   int t0
//       1:   call f()
//       2:   int t2
//       3:   t2 = call f()
//       4:   t0 = t2
//       5:   int t6
//       6:   t6 = call f()
//       7:   int t7
//       8:   t7 = call f()
//       9:   int t8
//      10:   t8 = call f()
//      11:   int t9
//      12:   t9 = call f()
//      13:   ret t0
int f() { return 0; }

int main() {
    int i = 0;
    int j = 0;
    ++i;
    f();
    --i;
    --j;
    i = f();
    j = f() + f() + f() + f();
    return i;
}