//10901103
int main() {
    float s = 0.0;

    for (float i = 1.0; i <= 30.0; i += 1.0) {
        for (float j = 1.0; j <= 30.0; j += 1.0) {
            s = s + 1.0 / (i * i * j * j);
        }
    }

    /* All bits of the mantissa, see basel_series.wl. */
    return s * 4194304.0;
}
