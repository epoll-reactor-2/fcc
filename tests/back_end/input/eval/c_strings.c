//2047
/* String literals and character arrays. */
int main(void) {
    int r = 0;
    char a[] = "abc";
    char b[8] = "ab";
    char c[3] = "abc";
    const char *p = "hello";
    char j[] = "foo" "bar";

    if (sizeof a == 4) r |= 1;
    if (sizeof b == 8 && b[2] == 0 && b[7] == 0) r |= 2;
    if (sizeof c == 3 && c[2] == 'c') r |= 4;
    if (sizeof "hello" == 6) r |= 8;
    if (p[4] == 'o' && p[5] == 0) r |= 16;
    if ("xyz"[1] == 'y') r |= 32;
    if (*("xyz" + 2) == 'z') r |= 64;
    if (sizeof j == 7 && j[3] == 'b') r |= 128;
    a[0] = 'z';
    if (a[0] == 'z' && a[1] == 'b') r |= 256;
    if (sizeof "a\0b" == 4) r |= 512;
    if ("\101"[0] == 'A' && "\x7f"[0] == 127) r |= 1024;
    return r;
}
