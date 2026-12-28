//fun main():
//       0:   float t0
//       1:   t0 = 1.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   double t3
//       6:   float t4
//       7:   double t5
//       8:   t0 = 1.570402
//       9:   double t6
//      10:   t6 = 1.570796 - t0
//      11:   ret t6 < 0.001000
int main() {
    float p = 1.0;

    for (float n = 1.0; n <= 1000.0; n += 1.0) {
        float m = 4.0 * n * n;
        p = p * m / (m - 1.0);
    }

    /* pi / 2 */
    return (1.570796 - p) < 0.001;
}
