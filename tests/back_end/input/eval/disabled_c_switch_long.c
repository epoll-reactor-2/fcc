//7
/* Case labels that differ only above bit 31. Checks fcc currently fails. */
static int wide(long v) { switch (v) { case 0x100000000L: return 1; case 0: return 2; } return 3; }

int main(void) {
    int r = 0;
    if (wide(0x100000000L) == 1) r |= 1;
    if (wide(0) == 2) r |= 2;
    if (wide(1) == 3) r |= 4;
    return r;
}
