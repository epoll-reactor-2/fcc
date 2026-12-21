//1790
/* Address of array member is address of the array. */
struct ti { int dt; unsigned long arity[16]; int tail; };
struct ir { struct ti type_info; int after; };
int main(void) {
    struct ir x;
    struct ir *i = &x;
    x.after = 7; x.type_info.tail = 9; x.type_info.arity[3] = 5;
    for (unsigned long k = 0; k < sizeof (i->type_info.arity) / sizeof (unsigned long); ++k) (*&i->type_info.arity)[k] = 0;
    unsigned long (*p)[16] = &x.type_info.arity;
    return x.after * 100 + x.type_info.tail * 10 + (int) x.type_info.arity[3] + (p == &x.type_info.arity) * 1000;
}
