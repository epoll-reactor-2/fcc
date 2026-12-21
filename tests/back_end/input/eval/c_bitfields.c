//255
/* Bit-fields: layout, signed and unsigned fields, stores,
   compound assignments, increments, initializers. */
struct flags {
    unsigned int a : 3;
    unsigned int b : 5;
    int          s : 4;
    unsigned int   : 0;
    unsigned int c : 30;
    unsigned int d : 4;
    char         x;
    int            : 8;
    unsigned char e : 2;
};

struct opcode { unsigned int op : 11; unsigned int pad : 5; unsigned short tag; };
struct flex { int n; int data[]; };

union pun { struct opcode o; unsigned int u; };

static struct flags g = { 5, 17, -3, 123456, 9, 'q', 2 };

int main(void) {
    int r = 0;
    struct flags f = { .b = 31, .a = 7, .s = -8 };
    if (sizeof (struct flags) == 12 && sizeof (struct opcode) == 4 && sizeof (struct flex) == 4) r |= 1;
    if (f.a == 7 && f.b == 31 && f.s == -8 && f.c == 0 && f.e == 0) r |= 2;
    f.s = 7;
    f.a += 2;
    f.b |= 0;
    f.c = 0x3fffffff;
    f.d--;
    if (f.s == 7 && f.a == 1 && f.b == 31 && f.c == 0x3fffffff && f.d == 15) r |= 4;
    int old = f.e++;
    int neu = ++f.e;
    if (old == 0 && neu == 2 && f.e == 2) r |= 8;
    f.s = 9;
    if (f.s == -7) r |= 16;
    if (g.a == 5 && g.b == 17 && g.s == -3 && g.c == 123456 && g.d == 9 && g.x == 'q' && g.e == 2) r |= 32;
    struct flags *p = &f;
    p->b = 3;
    if (p->b == 3 && f.a == 1 && (p->a = 6) == 6) r |= 64;
    union pun u;
    u.u = 0;
    u.o.op = 0x5a5;
    u.o.pad = 3;
    u.o.tag = 0x1234;
    if (u.u == 0x12341da5u) r |= 128;
    return r;
}
