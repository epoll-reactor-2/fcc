//fun f():
//       0:   ret 0
//fun main():
//       0:   int t0
//       1:   call f()
//       2:   t0 = call f()
//       3:   int t2
//       4:   t2 = call f()
//       5:   int t3
//       6:   t3 = call f()
//       7:   int t5
//       8:   t5 = call f()
//       9:   int t7
//      10:   t7 = call f()
//      11:   ret t0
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