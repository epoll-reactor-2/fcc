//fun main():
//       0:   float t0
//       1:   t0.0 = 0.000000
//       2:   float t1
//       3:   t1.0 = 1.000000
//       4:   int t2
//       5:   float t3
//       6:   int t4
//       7:   float t5
//       8:   float t6
//       9:   float t7
//      10:   float t8
//      11:   float t9
//      12:   t0.1 = 2.599025
//      13:   int t10
//      14:   int t11
//      15:   t11.0 = t0.1 > 2.500000
//      16:   int t12
//      17:   t12.0 = t0.1 < 2.705800
//      18:   t10.0 = t11.0 && t12.0
//      19:   ret t10.0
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
