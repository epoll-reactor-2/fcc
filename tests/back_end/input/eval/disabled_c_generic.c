//255
/* _Generic selection by the controlling type. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    char c = 0;
    char s[] = "a";

    if (_Generic(c, char: 1, int: 2, long: 3, float: 4, double: 5, char *: 6, default: 7) == 1) r |= 1;
    if (_Generic(c + c, char: 1, int: 2, long: 3, float: 4, double: 5, char *: 6, default: 7) == 2) r |= 2;
    if (_Generic('a', char: 1, int: 2, long: 3, float: 4, double: 5, char *: 6, default: 7) == 2) r |= 4;
    if (_Generic(1L, char: 1, int: 2, long: 3, float: 4, double: 5, char *: 6, default: 7) == 3) r |= 8;
    if (_Generic(1.0f, char: 1, int: 2, long: 3, float: 4, double: 5, char *: 6, default: 7) == 4) r |= 16;
    if (_Generic(1.0, char: 1, int: 2, long: 3, float: 4, double: 5, char *: 6, default: 7) == 5) r |= 32;
    if (_Generic(s, char: 1, int: 2, long: 3, float: 4, double: 5, char *: 6, default: 7) == 6) r |= 64;
    if (_Generic(1u, char: 1, int: 2, long: 3, float: 4, double: 5, char *: 6, default: 7) == 7) r |= 128;
    return r;
}
