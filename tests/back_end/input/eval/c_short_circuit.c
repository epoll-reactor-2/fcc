//1504
/* && and || compute the right operand only when needed. */
static int calls;

static int touch(int v) {
    ++calls;
    return v;
}

static int first(const char *s) {
    return s && s[0] == 'x';
}

int main(void) {
    int r = 0;
    char *p = 0;
    if (first(p) == 0 && first("xy") == 1) r |= 1;
    if (0 && touch(1)) r |= 64;
    if (1 || touch(1)) r |= 2;
    if (touch(1) && touch(0)) r |= 64;
    if (touch(0) || touch(1)) r |= 4;
    int n = 0;
    int ok = p != 0 && p[n++] == 'a';
    if (!ok && n == 0) r |= 8;
    return r * 100 + calls;
}
