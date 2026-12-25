//127
/* Enumerator values, gaps, negatives and use as integers. */
enum e { A = -2, B, C, D = 10, E, F = D + B, G = 'a' };

int main(void) {
    int r = 0;
    enum e v = E;
    int a[E];

    if (A == -2 && B == -1 && C == 0) r |= 1;
    if (E == 11 && F == 9 && G == 97) r |= 2;
    if (v == 11) r |= 4;
    if (sizeof a == 44) r |= 8;
    if (B < 0) r |= 16;
    if (sizeof (enum e) == 4) r |= 32;
    v++;
    if (v == 12) r |= 64;
    return r;
}
