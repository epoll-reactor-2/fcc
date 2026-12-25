//2047
/* Fallthrough, default in the middle, nesting, Duff's device. */
static int mid(int v) {
    int r = 0;
    switch (v) {
    case 1: r += 1;
    default: r += 10;
    case 2: r += 100; break;
    case -3: r = 3;
    }
    return r;
}
static int duff(int count) {
    int n = (count + 3) / 4, r = 0;
    switch (count % 4) {
    case 0: do { r++;
    case 3:      r++;
    case 2:      r++;
    case 1:      r++;
            } while (--n > 0);
    }
    return r;
}
static int loop(void) {
    int r = 0;
    for (int i = 0; i < 6; ++i) {
        switch (i) {
        case 1: continue;
        case 4: break;
        default: r += i; break;
        }
        r += 100;
    }
    return r;
}
static int chars(char c) { switch (c) { case 'a': return 1; case '\n': return 2; case -1: return 3; } return 0; }

int main(void) {
    int r = 0;
    if (mid(1) == 111) r |= 1;
    if (mid(2) == 100) r |= 2;
    if (mid(7) == 110) r |= 4;
    if (mid(-3) == 3) r |= 8;
    if (duff(1) == 1 && duff(4) == 4) r |= 16;
    if (duff(10) == 10) r |= 32;
    if (loop() == 510) r |= 64;
    if (chars('a') == 1 && chars('\n') == 2) r |= 128;
    if (chars(-1) == 3 && chars('z') == 0) r |= 256;
    int x = 0; switch (2) { case 2: switch (3) { case 3: x = 5; break; } x++; break; }
    if (x == 6) r |= 512;
    int y = 1; switch (y) { case 0: y = 9; }
    if (y == 1) r |= 1024;
    return r;
}
