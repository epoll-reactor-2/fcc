//1
/* goto into and out of loops, do-while with continue and break. Checks fcc currently fails. */
int main(void) {
    int r = 0;
    int i = 0; do { if (++i < 3) continue; } while (i < 3);
    int j = 0; do j++; while (0);
    int k = 0; for (;;) { if (++k == 4) break; }
    int n = 0; for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) { if (b == 2) goto out; n++; } out:;
    int m = 0; goto inside; while (m < 5) { m += 10; inside: m++; }
    int c = 0; for (int a = 0, b = 10; a < b; ++a, --b) c++;
    int d = 0; if (1) if (0) d = 1; else d = 2;
    if (d == 2) r |= 1;
    int e = 0; while (e < 10) { e++; if (e % 2) continue; e++; }
    return r;
}
