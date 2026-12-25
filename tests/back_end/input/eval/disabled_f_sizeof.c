//1
/* Checks fcc currently fails: fcc returns 4. */
int main(void) {
    int r = 0;
    if (sizeof (double) == 8) r |= 1;
    return r;
}
