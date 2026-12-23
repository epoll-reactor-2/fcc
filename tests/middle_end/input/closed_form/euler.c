//fun main():
//       0:   float t0
//       1:   t0 = 1.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   t2 = 1.000000
//       6:   float t3
//       7:   float t4
//       8:   t0 = 2.718282
//       9:   int t5
//      10:   int t6
//      11:   t6 = t0 > 2.718280
//      12:   int t7
//      13:   t7 = t0 < 2.718290
//      14:   t5 = t6 && t7
//      15:   ret t5
int main() {
    float e = 1.0;
    float term = 1.0;

    for (float k = 1.0; k < 12.0; k += 1.0) {
        term = term / k;
        e = e + term;
    }

    return (e > 2.71828) && (e < 2.71829);
}
