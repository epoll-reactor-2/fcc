//fun work(int t0, int t1):
//       0:   int t16
//       1:   int t13
//       2:   int t2
//       3:   int t7
//       4:   int t9
//       5:   t7 = t0 * t1
//       6:   t9 = t7 + 4
//       7:   t13 = t9 * 10
//       8:   t16 = t13 + 45
//       9:   | | t2 = t16 * 10
//      10:   ret t2
//fun main():
//       0:   int t0
//       1:   t0 = call work(3, 4)
//       2:   ret t0
int work(int a, int b) {
    int r = 0;
    for (int i = 0; i < 10; ++i) {
        for (int j = 0; j < 10; ++j) {
            int k = a * b;
            int m = k + 4;
            r = r + m + j;
        }
    }
    return r;
}

int main() {
    return work(3, 4);
}
