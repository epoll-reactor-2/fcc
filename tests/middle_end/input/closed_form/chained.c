//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 1
//       4:   t0 = 120
//       5:   float t2
//       6:   t2 = 0.000000
//       7:   float t3
//       8:   t3 = 1.000000
//       9:   int t4
//      10:   t4 = 0
//      11:   double t5
//      12:   t2 = 5.368868
//      13:   int t6
//      14:   t6 = t2 > 5.360000
//      15:   int t7
//      16:   t7 = t2 < 5.380000
//      17:   ret t6 && t7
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
