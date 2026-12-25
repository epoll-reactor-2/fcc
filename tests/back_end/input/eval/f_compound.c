//31
/* Compound assignment, ternary and mixed operand types. */
int main(void) {
    int r = 0;
    volatile double x = 1.5;
    volatile float f = 1.5f;
    volatile int c = 1, i = 3;

    x += 0.5; x *= 4.0; x -= 2.0; x /= 2.0;
    if (x == 3.0) r |= 1;
    f += 0.5; f *= 4; f -= 2.0f; f /= 2;
    if (f == 3.0f) r |= 2;
    if ((c ? x : i) == 3.0) r |= 4;
    if (sizeof (c ? 1.0f : 2) == 4) r |= 8;
    double y = x = f = i;
    if (y == 3.0 && x == 3.0 && f == 3.0f) r |= 16;
    return r;
}
