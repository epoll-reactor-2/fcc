//fun main():
//       0:   int t0
//       1:   t0 = 27
//       2:   int t1
//       3:   t1 = 0
//       4:   int t2
//       5:   int t3
//       6:   int t4
//       7:   int t5
//       8:   int t6
//       9:   t1 = 111
//      10:   ret t1
int main() {
    int n = 27;
    int steps = 0;

    while (n != 1) {
        if (n % 2 == 0) {
            n = n / 2;
        } else {
            n = 3 * n + 1;
        }
        ++steps;
    }

    return steps;
}
