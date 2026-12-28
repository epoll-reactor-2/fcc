//fun f(float t0):
//       0:   float t1
//       1:   t1 = 0.000000
//       2:   float t2
//       3:   t2 = 1.000000
//       4:   float t3
//       5:   t3 = 0.000000
//       6:   | if t3 < t0 goto L8
//       7:   | jmp L18
//       8:   | double t4
//       9:   | t4 = 2.000000 * t3
//      10:   | double t5
//      11:   | t5 = t4 + 1.000000
//      12:   | double t6
//      13:   | t6 = t2 / t5
//      14:   | t1 = t1 + t6
//      15:   | t2 = t2 * -1.000000
//      16:   | t3 = t3 + 1.000000
//      17:   | jmp L6
//      18:   ret t1
//fun main():
//       0:   float t0
//       1:   t0 = call f(1000.000000)
//       2:   double t1
//       3:   t1 = 4.000000 * t0
//       4:   double t2
//       5:   t2 = t1 - 3.141593
//       6:   ret t2 < 0.010000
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
