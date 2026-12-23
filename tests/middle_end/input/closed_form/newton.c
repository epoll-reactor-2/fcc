//fun main():
//       0:   float t0
//       1:   t0 = 2.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   float t2
//       5:   t2 = 1.000000
//       6:   float t3
//       7:   float t4
//       8:   float t5
//       9:   float t6
//      10:   float t7
//      11:   float t8
//      12:   t1 = 1.414214
//      13:   int t9
//      14:   int t10
//      15:   t10 = t1 > 1.414210
//      16:   int t11
//      17:   t11 = t1 < 1.414220
//      18:   t9 = t10 && t11
//      19:   ret t9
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
