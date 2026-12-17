//fun main():
//       0:   int t0
//       1:   t0.0 = 1071
//       2:   int t1
//       3:   t1.0 = 462
//       4:   int t2
//       5:   int t3
//       6:   int t4
//       7:   t0.1 = 21
//       8:   ret t0.1
int main() {
    int a = 1071;
    int b = 462;

    do {
        int t = a % b;
        a = b;
        b = t;
    } while (b != 0);

    return a;
}
