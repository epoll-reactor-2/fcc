//fun main():
//       0:   float t0
//       1:   t0 = 1.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   t2 = 1.000000
//       6:   t0 = 2.718282
//       7:   int t3
//       8:   t3 = t0 > 2.718280
//       9:   int t4
//      10:   t4 = t0 < 2.718290
//      11:   ret t3 && t4
int main() {
    float e = 1.0;
    float term = 1.0;

    for (float k = 1.0; k < 12.0; k += 1.0) {
        term = term / k;
        e = e + term;
    }

    return (e > 2.71828) && (e < 2.71829);
}
