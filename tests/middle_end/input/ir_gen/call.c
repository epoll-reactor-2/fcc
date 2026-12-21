//fun f(int t0, int t1, int t2):
//       0:   int t3
//       1:   int t4
//       2:   t4 = t0 + t1
//       3:   t3 = t4 + t2
//       4:   ret t3
//fun main():
//       0:   call f(1, 2, 3)
//       1:   int t0
//       2:   t0 = call f(1, 2, 3)
//       3:   ret t0
int f(int a, int b, int c) {
    return a + b + c;
}

int main() {
    f(1, 2, 3);
    return f(1, 2, 3);
}