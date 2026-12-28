//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   float t3
//       6:   float t4
//       7:   float t5
//       8:   double t6
//       9:   t0 = 2.599025
//      10:   int t7
//      11:   t7 = t0 > 2.500000
//      12:   int t8
//      13:   t8 = t0 < 2.705800
//      14:   ret t7 && t8
int main() {
    float s = 0.0;

    for (float i = 1.0; i <= 30.0; i += 1.0) {
        for (float j = 1.0; j <= 30.0; j += 1.0) {
            s = s + 1.0 / (i * i * j * j);
        }
    }

    /* (pi^2 / 6)^2 */
    return (s > 2.5) && (s < 2.7058);
}
