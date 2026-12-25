//127
/* goto into and out of loops, do-while with continue and break. */
int main(void) {
    int r = 0;
    int i = 0; do { if (++i < 3) continue; } while (i < 3);
    if (i == 3) r |= 1;
    int j = 0; do j++; while (0);
    if (j == 1) r |= 2;
    int k = 0; for (;;) { if (++k == 4) break; }
    if (k == 4) r |= 4;
    int n = 0; for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) { if (b == 2) goto out; n++; } out:;
    if (n == 2) r |= 8;
    int m = 0; goto inside; while (m < 5) { m += 10; inside: m++; }
    if (m == 12) r |= 16;
    int c = 0; for (int a = 0, b = 10; a < b; ++a, --b) c++;
    if (c == 5) r |= 32;
    int e = 0; while (e < 10) { e++; if (e % 2) continue; e++; }
    if (e == 11) r |= 64;
    return r;
}
