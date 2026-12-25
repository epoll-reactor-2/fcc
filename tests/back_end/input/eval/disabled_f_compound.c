//7
/* Compound assignment, ternary and mixed operand types. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile double x = 1.5;
    volatile float f = 1.5f;
    volatile int c = 1, i = 3;

    x += 0.5; x *= 4.0; x -= 2.0; x /= 2.0;
    f += 0.5; f *= 4; f -= 2.0f; f /= 2;
    if ((c ? 1 : 2.5) / 2 == 0.5) r |= 1;
    if (f + i == 6.0f) r |= 2;
    if (i * 0.5 == 1.5) r |= 4;
    double y = x = f = i;
    return r;
}
