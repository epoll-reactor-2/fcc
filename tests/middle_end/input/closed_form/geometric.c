//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 1.000000
//       4:   int t2
//       5:   t2 = 0
//       6:   t0 = 1.999998
//       7:   double t3
//       8:   t3 = 2.000000 - t0
//       9:   ret t3 < 0.000010
int main() {
    float s = 0.0;
    float term = 1.0;

    for (int i = 0; i < 20; ++i) {
        s = s + term;
        term = term * 0.5;
    }

    return (2.0 - s) < 0.00001;
}
