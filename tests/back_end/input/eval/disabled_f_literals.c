//3
/* Decimal and hexadecimal floating literals, constant expressions. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    volatile double half = 0x1p-1;

    if (7 / 2 == 3 && 7 / 2.0 == 3.5) r |= 1;
    if (1 / 2 * 4.0 == 0.0) r |= 2;
    return r;
}
