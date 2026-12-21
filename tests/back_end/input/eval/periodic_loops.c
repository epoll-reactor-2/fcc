//1

/* Loops with branches on the counter modulo a period are replaced with */
/* closed forms. Each of them is compared against the same loop, whose */
/* accumulator has its address taken, so it is never transformed. */

int alt(int n) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        if (i % 2 == 0) {
            r += i;
        } else {
            r -= i;
        }
    }
    return r;
}

int alt_ref(int n) {
    int r = 0;
    int *p = &r;
    for (int i = 0; i < n; ++i) {
        if (i % 2 == 0) {
            r += i;
        } else {
            r -= i;
        }
    }
    return *p;
}

/* Unknown start, possibly negative: `i % 2 == 0` holds for negative */
/* even numbers too. */
int alt_from(int k, int n) {
    int r = 0;
    for (int i = k; i < n; ++i) {
        if (i % 2 == 0) {
            r += i;
        } else {
            r -= i;
        }
    }
    return r;
}

int alt_from_ref(int k, int n) {
    int r = 0;
    int *p = &r;
    for (int i = k; i < n; ++i) {
        if (i % 2 == 0) {
            r += i;
        } else {
            r -= i;
        }
    }
    return *p;
}

int third(int n, int a) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        if (i % 3 == 0) {
            r += a;
        }
    }
    return r;
}

int third_ref(int n, int a) {
    int r = 0;
    int *p = &r;
    for (int i = 0; i < n; ++i) {
        if (i % 3 == 0) {
            r += a;
        }
    }
    return *p;
}

/* Nested conditions, a mask, two sums. */
int mask(int k, int n) {
    int r = 0;
    int c = 0;
    for (int i = k; i < n; ++i) {
        if ((i & 3) == 1) {
            r += i;
        } else {
            if (i % 2 == 0) {
                r -= 2;
                c += 1;
            }
        }
    }
    return r * 7 + c;
}

int mask_ref(int k, int n) {
    int r = 0;
    int c = 0;
    int *p = &r;
    for (int i = k; i < n; ++i) {
        if ((i & 3) == 1) {
            r += i;
        } else {
            if (i % 2 == 0) {
                r -= 2;
                c += 1;
            }
        }
    }
    return *p * 7 + c;
}

int both(int n) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        if (i % 2 == 0 && i % 3 == 0) {
            r += 1;
        }
    }
    return r;
}

int both_ref(int n) {
    int r = 0;
    int *p = &r;
    for (int i = 0; i < n; ++i) {
        if (i % 2 == 0 && i % 3 == 0) {
            r += 1;
        }
    }
    return *p;
}

/* `i % 2 == 1` is false for negative odd numbers. With an unknown */
/* start this must not be treated as periodic. */
int odd_from(int k, int n) {
    int r = 0;
    for (int i = k; i < n; ++i) {
        if (i % 2 == 1) {
            r += i;
        }
    }
    return r;
}

int odd_from_ref(int k, int n) {
    int r = 0;
    int *p = &r;
    for (int i = k; i < n; ++i) {
        if (i % 2 == 1) {
            r += i;
        }
    }
    return *p;
}

/* The value of a remainder is used, start is known and not negative. */
int rem(int n) {
    int r = 0;
    for (int i = 0; i < n; ++i) {
        int t = i % 4;
        r += t;
    }
    return r;
}

int rem_ref(int n) {
    int r = 0;
    int *p = &r;
    for (int i = 0; i < n; ++i) {
        int t = i % 4;
        r += t;
    }
    return *p;
}

/* The same with a possibly negative start. */
int rem_from(int k, int n) {
    int r = 0;
    for (int i = k; i < n; ++i) {
        int t = i % 4;
        r += t;
    }
    return r;
}

int rem_from_ref(int k, int n) {
    int r = 0;
    int *p = &r;
    for (int i = k; i < n; ++i) {
        int t = i % 4;
        r += t;
    }
    return *p;
}

/* More than 2^31 iterations: the number of iterations does not fit */
/* in a signed int. */
int sum_from(int k, int n) {
    int r = 0;
    for (int i = k; i < n; ++i) {
        r += i;
    }
    return r;
}

int main() {
    for (int n = -3; n < 100; ++n) {
        if (alt(n) != alt_ref(n)) {
            return 10;
        }
        if (third(n, 7) != third_ref(n, 7)) {
            return 11;
        }
        if (both(n) != both_ref(n)) {
            return 12;
        }
        if (rem(n) != rem_ref(n)) {
            return 13;
        }
    }

    for (int k = -9; k < 9; ++k) {
        for (int n = k - 2; n < k + 40; ++n) {
            if (alt_from(k, n) != alt_from_ref(k, n)) {
                return 20;
            }
            if (mask(k, n) != mask_ref(k, n)) {
                return 21;
            }
            if (odd_from(k, n) != odd_from_ref(k, n)) {
                return 22;
            }
            if (rem_from(k, n) != rem_from_ref(k, n)) {
                return 23;
            }
        }
    }

    if (sum_from(-7, 2147483647) != 1073741797) {
        return 30;
    }
    if (alt_from(-7, 2147483647) != 1073741827) {
        return 31;
    }

    return 1;
}
