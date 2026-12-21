//fun quarter_pi_times(float t0):
//       0:   float t10
//       1:   t10 = t0 * 0.785148
//       2:   ret t10
//fun main():
//       0:   int t0
//       1:   float t1
//       2:   t1 = call quarter_pi_times(4.000000)
//       3:   t0 = t1 > 3.140000
//       4:   ret t0
float quarter_pi_times(float x) {
    float s = 0.0;
    float sign = 1.0;

    for (float n = 0.0; n < 1000.0; n += 1.0) {
        s = s + sign / (2.0 * n + 1.0);
        sign = sign * -1.0;
    }

    return x * s;
}

int main() {
    return quarter_pi_times(4.0) > 3.14;
}
