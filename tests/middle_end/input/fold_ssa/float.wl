//fun main():
//       0:   float t0
//       1:   t0.0 = 1.500000
//       2:   float t1
//       3:   float t2
//       4:   t2.0 = 3.000000
//       5:   t1.0 = 3.000000
//       6:   float t3
//       7:   float t4
//       8:   t4.0 = 2.500000
//       9:   t3.0 = 2.500000
//      10:   | int t5
//      11:   | t5.0 = 1
//      12:   jmp L14
//      13:   jmp L17
//      14:   float t6
//      15:   t6.0 = 1.250000
//      16:   t3.1 = 1.250000
//      17:   float t7
//      18:   t7.0 = 0.000000
//      19:   float t8
//      20:   float t9
//      21:   t9.0 = 1.500000 / 0.000000
//      22:   t8.0 = t9.0
//      23:   int t10
//      24:   int t11
//      25:   t11.0 = t3.1 < 3.000000
//      26:   int t12
//      27:   t12.0 = t8.0 > 3.000000
//      28:   t10.0 = t11.0 + t12.0
//      29:   ret t10.0
int main() {
    float a = 1.5;
    float b = a * 2.0;
    float c = b - 0.5;

    if (c > 2.0) {
        c = c / 2.0;
    }

    /* Infinity is left to the target. */
    float zero = 0.0;
    float inf = a / zero;

    return (c < b) + (inf > b);
}
