//fun f(float t0):
//       0:   float t1
//       1:   t1 = 0.000000
//       2:   float t2
//       3:   t2 = 1.000000
//       4:   float t3
//       5:   t3 = 0.000000
//       6:   | if t3 < t0 goto L8
//       7:   | jmp L22
//       8:   | float t4
//       9:   | float t5
//      10:   | float t6
//      11:   | float t7
//      12:   | t7 = 2.000000 * t3
//      13:   | t6 = t7 + 1.000000
//      14:   | t5 = t2 / t6
//      15:   | t4 = t1 + t5
//      16:   | t1 = t4
//      17:   | float t8
//      18:   | t8 = t2 * -1.000000
//      19:   | t2 = t8
//      20:   | t3 = t3 + 1.000000
//      21:   | jmp L6
//      22:   ret t1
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
