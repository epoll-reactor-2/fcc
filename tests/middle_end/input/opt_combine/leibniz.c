//fun main():
//       0:   ret 1
int main() {
    float s = 0.0;
    float sign = 1.0;

    for (float n = 0.0; n < 1000000.0; n += 1.0) {
        s = s + sign / (2.0 * n + 1.0);
        sign = sign * -1.0;
    }

    return ((4.0 * s) - 3.14159265358979323846) < 0.00001;
}
