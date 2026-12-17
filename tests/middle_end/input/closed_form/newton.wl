//fun main():
//       0:   float t0
//       1:   t0.0 = 2.000000
//       2:   float t1
//       3:   t1.0 = 1.000000
//       4:   float t2
//       5:   t2.0 = 1.000000
//       6:   int t3
//       7:   float t4
//       8:   float t5
//       9:   float t6
//      10:   float t7
//      11:   float t8
//      12:   int t9
//      13:   float t10
//      14:   t1.1 = 1.414214
//      15:   int t11
//      16:   int t12
//      17:   t12.0 = t1.1 > 1.414210
//      18:   int t13
//      19:   t13.0 = t1.1 < 1.414220
//      20:   t11.0 = t12.0 && t13.0
//      21:   ret t11.0
int main() {
    float x = 2.0;
    float guess = 1.0;
    float delta = 1.0;

    while (delta > 0.00001) {
        float next = (guess + x / guess) * 0.5;

        delta = guess - next;
        if (delta < 0.0) {
            delta = 0.0 - delta;
        }
        guess = next;
    }

    /* sqrt(2) */
    return (guess > 1.41421) && (guess < 1.41422);
}
