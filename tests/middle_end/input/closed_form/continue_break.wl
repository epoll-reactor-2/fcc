//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//       4:   int t2
//       5:   int t3
//       6:   int t4
//       7:   int t5
//       8:   t0.1 = 8
//       9:   t1.1 = 4
//      10:   int t6
//      11:   int t7
//      12:   t7.0 = t0.1 * 10
//      13:   t6.0 = t7.0 + t1.1
//      14:   ret t6.0
int main() {
    int i = 0;
    int k = 0;

    while (1) {
        i = i + 1;
        if (i < 5) {
            continue;
        }
        k = k + 1;
        if (k > 3) {
            break;
        }
    }

    return i * 10 + k;
}
