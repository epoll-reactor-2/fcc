//63
/* Union members share storage (little endian). */
union u { unsigned int w; unsigned char b[4]; unsigned short h[2]; };
union fp { float f; unsigned int u; };

int main(void) {
    int r = 0;
    union u u;
    union fp p;
    u.w = 0x11223344;
    p.f = 1.0f;

    if (sizeof (union u) == 4) r |= 1;
    if (u.b[0] == 0x44 && u.b[3] == 0x11) r |= 2;
    if (u.h[1] == 0x1122) r |= 4;
    u.b[1] = 0xff;
    if (u.w == 0x1122ff44) r |= 8;
    if (p.u == 0x3f800000u) r |= 16;
    p.u = 0x40000000u;
    if (p.f == 2.0f) r |= 32;
    return r;
}
