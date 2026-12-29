//63
/* GNU __auto_type: type of variable is type of its initializer. */
struct point { int x; long y; };

int main(void) {
    int  r = 0;
    char c = 3;
    int  arr[4] = { 1, 2, 3, 4 };
    struct point p = { 5, 6 };

    const __auto_type a = c;
    __auto_type b = 1L << 40;
    __auto_type q = arr;
    __auto_type s = p;
    __auto_type d = 1.5, e = d;

    if (sizeof (a) == 1 && a == 3) r |= 1;
    if (sizeof (b) == 8 && b >> 40 == 1) r |= 2;
    if (sizeof (q) == 8 && q[2] == 3) r |= 4;
    s.x = 7;
    if (s.x == 7 && s.y == 6 && p.x == 5) r |= 8;
    if (e * 2 == 3) r |= 16;
    {
        /* Name is not visible in its own initializer. */
        __auto_type c = a + 1;
        if (c == 4 && sizeof (c) == 4) r |= 32;
    }
    return r;
}
