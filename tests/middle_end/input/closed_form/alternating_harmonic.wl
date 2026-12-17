//fun main():
//       0:   float t0
//       1:   t0.0 = 0.000000
//       2:   float t1
//       3:   t1.0 = 1.000000
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//       7:   int t4
//       8:   int t5
//       9:   float t6
//      10:   float t7
//      11:   float t8
//      12:   float t9
//      13:   float t10
//      14:   t0.1 = 0.692646
//      15:   int t11
//      16:   int t12
//      17:   t12.0 = t0.1 > 0.692000
//      18:   int t13
//      19:   t13.0 = t0.1 < 0.694000
//      20:   t11.0 = t12.0 && t13.0
//      21:   ret t11.0
int main() {
    float s = 0.0;
    float k = 1.0;

    for (int i = 0; i < 1000; ++i) {
        if (i % 2 == 0) {
            s = s + 1.0 / k;
        } else {
            s = s - 1.0 / k;
        }
        k = k + 1.0;
    }

    /* ln 2 */
    return (s > 0.692) && (s < 0.694);
}
