//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   t2 = 0.000000
//       6:   double t3
//       7:   double t4
//       8:   double t5
//       9:   t0 = 0.785399
//      10:   double t6
//      11:   t6 = 4.000000 * t0
//      12:   double t7
//      13:   t7 = t6 - 3.141593
//      14:   ret t7 < 0.000010
int main() {
    float s = 0.0;
    float sign = 1.0;

    for (float n = 0.0; n < 1000000.0; n += 1.0) {
        s = s + sign / (2.0 * n + 1.0);
        sign = sign * -1.0;
    }

    return ((4.0 * s) - 3.14159265358979323846) < 0.00001;
}
