//127
/* Conversions to narrower integer types truncate. */
static _Bool is_byte(int imm) { return imm == (int) (signed char) imm; }
static int s8(int v) { return (signed char) v; }
static unsigned int u8(unsigned int v) { return (unsigned char) v; }
static int s16(int v) { return (short) v; }

int main(void) {
    int r = 0;
    if (is_byte(5)) r |= 1;
    if (!is_byte(0xa0)) r |= 2;
    if (is_byte(-3)) r |= 4;
    if (s8(0x1a0) == -0x60) r |= 8;
    if (u8(0x1a0) == 0xa0) r |= 16;
    if (s16(0x18000) == -0x8000) r |= 32;
    unsigned char b = 200;
    int x = b;
    if (x == 200) r |= 64;
    return r;
}
