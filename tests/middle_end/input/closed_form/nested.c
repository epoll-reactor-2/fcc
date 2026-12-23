//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   float t3
//       6:   float t4
//       7:   float t5
//       8:   float t6
//       9:   float t7
//      10:   t0 = 2.599025
//      11:   int t8
//      12:   int t9
//      13:   t9 = t0 > 2.500000
//      14:   int t10
//      15:   t10 = t0 < 2.705800
//      16:   t8 = t9 && t10
//      17:   ret t8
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
