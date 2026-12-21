//3221
/* GNU case ranges. */
static int kind(int c) {
    switch (c) {
    case '0' ... '9': return 1;
    case 'a' ... 'z':
    case 'A' ... 'Z': return 2;
    case ' ': return 3;
    default: return 0;
    }
}

int main(void) {
    return kind('5') + kind('q') * 10 + kind('Q') * 100 + kind(' ') * 1000 + kind('!') * 10000;
}
