//fun main():
//       0:   float t0
//       1:   t0.0 = 0.000000
//       2:   float t1
//       3:   t1.0 = 1.000000
//       4:   int t2
//       5:   float t3
//       6:   float t4
//       7:   float t5
//       8:   t0.1 = 1.644725
//       9:   int t6
//      10:   float t7
//      11:   t7.0 = 1.644934 - t0.1
//      12:   t6.0 = t7.0 < 0.001000
//      13:   ret t6.0
int main() {
    float s = 0.0;

    for (float n = 1.0; n <= 4096.0; n += 1.0) {
        s = s + 1.0 / (n * n);
    }

    /* pi^2 / 6 */
    return (1.644934 - s) < 0.001;
}
