//fun main():
//       0:   float t0
//       1:   t0 = 1.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   float t3
//       6:   float t4
//       7:   float t5
//       8:   float t6
//       9:   float t7
//      10:   t0 = 1.570402
//      11:   int t8
//      12:   float t9
//      13:   t9 = 1.570796 - t0
//      14:   t8 = t9 < 0.001000
//      15:   ret t8
int main() {
    float p = 1.0;

    for (float n = 1.0; n <= 1000.0; n += 1.0) {
        float m = 4.0 * n * n;
        p = p * m / (m - 1.0);
    }

    /* pi / 2 */
    return (1.570796 - p) < 0.001;
}
