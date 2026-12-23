//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 1
//       4:   int t2
//       5:   t0 = 120
//       6:   float t3
//       7:   t3 = 0.000000
//       8:   float t4
//       9:   t4 = 1.000000
//      10:   int t5
//      11:   t5 = 0
//      12:   float t6
//      13:   float t7
//      14:   float t8
//      15:   t3 = 5.368868
//      16:   int t9
//      17:   int t10
//      18:   t10 = t3 > 5.360000
//      19:   int t11
//      20:   t11 = t3 < 5.380000
//      21:   t9 = t10 && t11
//      22:   ret t9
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
