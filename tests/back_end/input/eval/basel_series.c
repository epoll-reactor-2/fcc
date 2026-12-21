//13796956
int main() {
    float s = 0.0;

    for (float n = 1.0; n <= 4096.0; n += 1.0) {
        s = s + 1.0 / (n * n);
    }

    // All bits of the mantissa: the sum computed at compile time
    // must be the one computed at run time.
    return s * 8388608.0;
}
