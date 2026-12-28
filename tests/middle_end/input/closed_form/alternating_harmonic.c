//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   double t4
//       8:   double t5
//       9:   t0 = 0.692646
//      10:   int t6
//      11:   t6 = t0 > 0.692000
//      12:   int t7
//      13:   t7 = t0 < 0.694000
//      14:   ret t6 && t7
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
