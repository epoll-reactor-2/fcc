//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   double t3
//       6:   t0 = 1.644725
//       7:   double t4
//       8:   t4 = 1.644934 - t0
//       9:   ret t4 < 0.001000
int main() {
    float s = 0.0;

    for (float n = 1.0; n <= 4096.0; n += 1.0) {
        s = s + 1.0 / (n * n);
    }

    /* pi^2 / 6 */
    return (1.644934 - s) < 0.001;
}
