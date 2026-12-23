//fun main():
//       0:   float t0
//       1:   t0 = 1.500000
//       2:   float t1
//       3:   float t2
//       4:   t2 = 3.000000
//       5:   t1 = 3.000000
//       6:   float t3
//       7:   float t4
//       8:   t4 = 2.500000
//       9:   t3 = 2.500000
//      10:   jmp L12
//      11:   jmp L15
//      12:   float t5
//      13:   t5 = 1.250000
//      14:   t3 = 1.250000
//      15:   float t6
//      16:   t6 = 0.000000
//      17:   float t7
//      18:   float t8
//      19:   t8 = 1.500000 / 0.000000
//      20:   t7 = t8
//      21:   int t9
//      22:   int t10
//      23:   t10 = t3 < 3.000000
//      24:   int t11
//      25:   t11 = t7 > 3.000000
//      26:   t9 = t10 + t11
//      27:   ret t9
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
