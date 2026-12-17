//fun main():
//       0:   float t0
//       1:   t0.0 = 0.000000
//       2:   float t1
//       3:   t1.0 = 1.000000
//       4:   float t2
//       5:   t2.0 = 0.000000
//       6:   int t3
//       7:   float t4
//       8:   float t5
//       9:   float t6
//      10:   float t7
//      11:   float t8
//      12:   t0.1 = 0.785399
//      13:   int t9
//      14:   float t10
//      15:   float t11
//      16:   t11.0 = 4.000000 * t0.1
//      17:   t10.0 = t11.0 - 3.141593
//      18:   t9.0 = t10.0 < 0.000010
//      19:   ret t9.0
int main() {
    float s = 0.0;
    float sign = 1.0;

    for (float n = 0.0; n < 1000000.0; n += 1.0) {
        s = s + sign / (2.0 * n + 1.0);
        sign = sign * -1.0;
    }

    return ((4.0 * s) - 3.14159265358979323846) < 0.00001;
}
