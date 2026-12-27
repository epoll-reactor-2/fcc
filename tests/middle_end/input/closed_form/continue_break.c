//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 0
//       4:   t0 = 8
//       5:   t1 = 4
//       6:   int t2
//       7:   t2 = t0 * 10
//       8:   ret t2 + t1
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
