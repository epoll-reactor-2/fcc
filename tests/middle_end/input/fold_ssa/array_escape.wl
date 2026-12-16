//fun f(int * t0):
//       0:   *t0 = 4
//       1:   ret 0
//fun main():
//       0:   int t0[3]
//       1:   int * t1
//       2:   t1.0 = t0 + 0
//       3:   *t1.0 = 1
//       4:   int * t2
//       5:   t2.0 = t0
//       6:   call f(t2.0)
//       7:   int * t3
//       8:   t3.0 = t0 + 0
//       9:   ret *t3.0
int f(int *p) {
    *p = 4;
    return 0;
}

int main() {
    int a[3];
    a[0] = 1;
    int *p = a;
    f(p);
    return a[0];
}
