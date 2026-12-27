//fun main():
//       0:   float t0
//       1:   t0 = 1.500000
//       2:   float t1
//       3:   t1 = 3.000000
//       4:   float t2
//       5:   t2 = 2.500000
//       6:   jmp L8
//       7:   jmp L9
//       8:   t2 = 1.250000
//       9:   float t3
//      10:   t3 = 0.000000
//      11:   float t4
//      12:   t4 = 1.500000 / 0.000000
//      13:   int t5
//      14:   t5 = t2 < 3.000000
//      15:   int t6
//      16:   t6 = t4 > 3.000000
//      17:   ret t5 + t6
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
