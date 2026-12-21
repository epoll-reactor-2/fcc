//fun f(float t0):
//       0:   float t1
//       1:   t1 = 0.000000
//       2:   float t2
//       3:   t2 = 1.000000
//       4:   float t3
//       5:   t3 = 0.000000
//       6:   | int t4
//       7:   | t4 = t3 < t0
//       8:   | if t4 != 0 goto L10
//       9:   | jmp L24
//      10:   | float t5
//      11:   | float t6
//      12:   | float t7
//      13:   | float t8
//      14:   | t8 = 2.000000 * t3
//      15:   | t7 = t8 + 1.000000
//      16:   | t6 = t2 / t7
//      17:   | t5 = t1 + t6
//      18:   | t1 = t5
//      19:   | float t9
//      20:   | t9 = t2 * -1.000000
//      21:   | t2 = t9
//      22:   | t3 = t3 + 1.000000
//      23:   | jmp L6
//      24:   ret t1
//fun main():
//       0:   int t0
//       1:   float t1
//       2:   float t2
//       3:   float t3
//       4:   t3 = call f(1000.000000)
//       5:   t2 = 4.000000 * t3
//       6:   t1 = t2 - 3.141593
//       7:   t0 = t1 < 0.010000
//       8:   ret t0
float f(float terms) {
    float s = 0.0;
    float sign = 1.0;

    for (float n = 0.0; n < terms; n += 1.0) {
        s = s + sign / (2.0 * n + 1.0);
        sign = sign * -1.0;
    }

    return s;
}

int main() {
    return (4.0 * f(1000.0) - 3.14159265358979323846) < 0.01;
}
