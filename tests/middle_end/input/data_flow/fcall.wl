//fun f():
//       0:   ret 0
//fun main():
//       0:   int t0
//       1:   call f()
//       2:   int t2
//       3:   t2.0 = call f()
//       4:   t0.0 = t2.0
//       5:   int t4
//       6:   t4.0 = call f()
//       7:   int t6
//       8:   t6.0 = call f()
//       9:   int t8
//      10:   t8.0 = call f()
//      11:   int t9
//      12:   t9.0 = call f()
//      13:   ret t0.0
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