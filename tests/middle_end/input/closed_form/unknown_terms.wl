//fun f(float t0):
//       0:   float t1
//       1:   t1.0 = 0.000000
//       2:   float t2
//       3:   t2.0 = 1.000000
//       4:   float t3
//       5:   t3.0 = 0.000000
//            | t9.0 = φ(t9.undef, t9.1)
//            | t8.0 = φ(t8.undef, t8.1)
//            | t7.0 = φ(t7.undef, t7.1)
//            | t6.0 = φ(t6.undef, t6.1)
//            | t5.0 = φ(t5.undef, t5.1)
//            | t4.0 = φ(t4.undef, t4.1)
//            | t3.1 = φ(t3.0, t3.2)
//            | t2.1 = φ(t2.0, t2.2)
//            | t1.1 = φ(t1.0, t1.2)
//       6:   | int t4
//       7:   | t4.1 = t3.1 < t0
//       8:   | if t4.1 != 0 goto L10
//       9:   | jmp L24
//      10:   | float t5
//      11:   | float t6
//      12:   | float t7
//      13:   | float t8
//      14:   | t8.1 = 2.000000 * t3.1
//      15:   | t7.1 = t8.1 + 1.000000
//      16:   | t6.1 = t2.1 / t7.1
//      17:   | t5.1 = t1.1 + t6.1
//      18:   | t1.2 = t5.1
//      19:   | float t9
//      20:   | t9.1 = t2.1 * -1.000000
//      21:   | t2.2 = t9.1
//      22:   | t3.2 = t3.1 + 1.000000
//      23:   | jmp L6
//      24:   ret t1.1
//fun main():
//       0:   int t0
//       1:   float t1
//       2:   float t2
//       3:   float t3
//       4:   t3.0 = call f(1000.000000)
//       5:   t2.0 = 4.000000 * t3.0
//       6:   t1.0 = t2.0 - 3.141593
//       7:   t0.0 = t1.0 < 0.010000
//       8:   ret t0.0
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
