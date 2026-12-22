//0
/* Case labels inside nested statements of switch body. */

/* Duff's device: copy of n elements. */
int duff(int *to, int *from, int n) {
    int count = (n + 3) / 4;
    switch (n % 4) {
    case 0: do { *to++ = *from++;
    case 3:      *to++ = *from++;
    case 2:      *to++ = *from++;
    case 1:      *to++ = *from++;
            } while (--count > 0);
    }
    return n;
}

int classify(int v) {
    int r = 0;
    switch (v) {
    case 1: {
        r = 10;
        if (v > 0) {
    case 2:
            r += 5;
            break;
        }
        r = 99;
        break;
    }
    case 3:
        for (int i = 0; i < 10; ++i) {
            if (i == 2)
                break; /* Exits the loop, not the switch. */
            r += 1;
        }
        r += 100;
        break;
    default:
        if (v < 0) {
    case 4:
            r = 7;
        }
    }
    return r;
}

int main() {
    int a[7] = {1, 2, 3, 4, 5, 6, 7};
    int b[7] = {0};
    int sum = 0;

    duff(b, a, 7);
    for (int i = 0; i < 7; ++i)
        sum += b[i];
    if (sum != 28)
        return 1;

    if (classify(1) != 15) return 2;
    if (classify(2) != 5) return 3;
    if (classify(3) != 102) return 4;
    if (classify(4) != 7) return 5;
    if (classify(-1) != 7) return 6;
    if (classify(9) != 0) return 7;

    /* continue of enclosing loop inside lowered switch. */
    int n = 0;
    for (int i = 0; i < 5; ++i) {
        switch (i) {
        case 0: {
        case 1:
            continue;
        }
        default:
            n += i;
        }
        n += 1000;
    }
    if (n != 3009)
        return 8;
    return 0;
}
