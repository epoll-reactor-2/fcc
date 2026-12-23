//fun work(int t0, int t1):
//       0:   int t16
//       1:   int t15
//       2:   int t2
//       3:   int t5
//       4:   int t7
//       5:   t5 = t0 * t1
//       6:   t7 = t5 + 4
//       7:   t15 = 10 * t7
//       8:   t16 = 45 + t15
//       9:   t2 = t16 * 10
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
