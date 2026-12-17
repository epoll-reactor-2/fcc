//fun main():
//       0:   float t0
//       1:   t0.0 = 1.000000
//       2:   float t1
//       3:   t1.0 = 1.000000
//       4:   float t2
//       5:   t2.0 = 1.000000
//       6:   int t3
//       7:   float t4
//       8:   float t5
//       9:   t0.1 = 2.718282
//      10:   int t6
//      11:   int t7
//      12:   t7.0 = t0.1 > 2.718280
//      13:   int t8
//      14:   t8.0 = t0.1 < 2.718290
//      15:   t6.0 = t7.0 && t8.0
//      16:   ret t6.0
int main() {
    float e = 1.0;
    float term = 1.0;

    for (float k = 1.0; k < 12.0; k += 1.0) {
        term = term / k;
        e = e + term;
    }

    return (e > 2.71828) && (e < 2.71829);
}
