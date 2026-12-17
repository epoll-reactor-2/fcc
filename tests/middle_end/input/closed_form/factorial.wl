//fun main():
//       0:   int t0
//       1:   t0.0 = 1
//       2:   int t1
//       3:   t1.0 = 1
//       4:   int t2
//       5:   int t3
//       6:   t0.1 = 3628800
//       7:   ret t0.1
int main() {
    int r = 1;

    for (int i = 1; i <= 10; ++i) {
        r = r * i;
    }

    return r;
}
