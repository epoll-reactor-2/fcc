//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   float t3
//       6:   float t4
//       7:   t0 = 1.644725
//       8:   int t5
//       9:   float t6
//      10:   t6 = 1.644934 - t0
//      11:   t5 = t6 < 0.001000
//      12:   ret t5
int main() {
    float s = 0.0;

    for (float n = 1.0; n <= 4096.0; n += 1.0) {
        s = s + 1.0 / (n * n);
    }

    /* pi^2 / 6 */
    return (1.644934 - s) < 0.001;
}
