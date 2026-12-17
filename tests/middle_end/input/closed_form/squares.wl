//fun main():
//       0:   int t0
//       1:   t0.0 = 0
//       2:   int t1
//       3:   t1.0 = 0
//       4:   int t2
//       5:   int t3
//       6:   t0.1 = 216474736
//       7:   ret t0.1
int main() {
    int s = 0;

    /* Wraps around modulo 2^32, as at run time. */
    for (int i = 0; i < 100000; ++i) {
        s += i * i;
    }

    return s;
}
