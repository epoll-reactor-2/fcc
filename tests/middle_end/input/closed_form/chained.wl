//fun main():
//       0:   int t0
//       1:   t0.0 = 1
//       2:   int t1
//       3:   t1.0 = 1
//       4:   int t2
//       5:   int t3
//       6:   t0.1 = 120
//       7:   float t4
//       8:   t4.0 = 0.000000
//       9:   float t5
//      10:   t5.0 = 1.000000
//      11:   int t6
//      12:   t6.0 = 0
//      13:   int t7
//      14:   float t8
//      15:   float t9
//      16:   float t10
//      17:   t4.1 = 5.368868
//      18:   int t11
//      19:   int t12
//      20:   t12.0 = t4.1 > 5.360000
//      21:   int t13
//      22:   t13.0 = t4.1 < 5.380000
//      23:   t11.0 = t12.0 && t13.0
//      24:   ret t11.0
int main() {
    int terms = 1;

    for (int i = 1; i <= 5; ++i) {
        terms = terms * i;
    }

    float h = 0.0;
    float k = 1.0;

    /* The bound is known once the loop above is computed. */
    for (int j = 0; j < terms; ++j) {
        h = h + 1.0 / k;
        k = k + 1.0;
    }

    return (h > 5.36) && (h < 5.38);
}
