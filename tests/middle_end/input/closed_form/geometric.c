//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   int t2
//       5:   t2 = 0
//       6:   float t3
//       7:   float t4
//       8:   t0 = 1.999998
//       9:   int t5
//      10:   float t6
//      11:   t6 = 2.000000 - t0
//      12:   t5 = t6 < 0.000010
//      13:   ret t5
int main() {
    float s = 0.0;
    float term = 1.0;

    for (int i = 0; i < 20; ++i) {
        s = s + term;
        term = term * 0.5;
    }

    return (2.0 - s) < 0.00001;
}
