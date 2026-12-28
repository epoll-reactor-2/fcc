//1
/* sizeof of double. */
int main(void) {
    int r = 0;
    if (sizeof (double) == 8) r |= 1;
    return r;
}
