//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int * t1
//       3:   t1 = &t0
//       4:   *t1 = 2
//       5:   int t2
//       6:   t2 = t0 + 1
//       7:   ret t2
int main() {
    int a = 1;
    int *p = &a;
    *p = 2;
    int b = a + 1;
    return b;
}
