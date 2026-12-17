//fun main():
//       0:   float t0
//       1:   t0.0 = 0.000000
//       2:   float t1
//       3:   t1.0 = 1.000000
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//       7:   float t4
//       8:   float t5
//       9:   t0.1 = 1.999998
//      10:   int t6
//      11:   float t7
//      12:   t7.0 = 2.000000 - t0.1
//      13:   t6.0 = t7.0 < 0.000010
//      14:   ret t6.0
int main() {
    float s = 0.0;
    float term = 1.0;

    for (int i = 0; i < 20; ++i) {
        s = s + term;
        term = term * 0.5;
    }

    return (2.0 - s) < 0.00001;
}
