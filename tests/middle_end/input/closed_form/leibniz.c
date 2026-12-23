//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   t2 = 0.000000
//       6:   float t3
//       7:   float t4
//       8:   float t5
//       9:   float t6
//      10:   float t7
//      11:   t0 = 0.785399
//      12:   int t8
//      13:   float t9
//      14:   float t10
//      15:   t10 = 4.000000 * t0
//      16:   t9 = t10 - 3.141593
//      17:   t8 = t9 < 0.000010
//      18:   ret t8
int main() {
    float s = 0.0;
    float sign = 1.0;

    for (float n = 0.0; n < 1000000.0; n += 1.0) {
        s = s + sign / (2.0 * n + 1.0);
        sign = sign * -1.0;
    }

    return ((4.0 * s) - 3.14159265358979323846) < 0.00001;
}
