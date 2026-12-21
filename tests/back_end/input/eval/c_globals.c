//1023
/* Objects with static storage: globals, static locals,
   string literals, initializers with addresses. */
int counter = 5;
static long big = 3000000000L;
int table[4] = { 1, 2 };
char msg[] = "hey";
const char *names[] = { "zero", "one", "two" };
int *ptr_to_table = &table[1];
static char buf[8];

int next(void) {
    static int calls = 0;
    calls = calls + 1;
    return calls;
}

int len(const char *s) {
    int n = 0;
    while (s[n] != '\0')
        ++n;
    return n;
}

int main() {
    int r = 0;
    next();
    next();
    if (next() == 3) r = r | 1;
    counter += 10;
    if (counter == 15) r = r | 2;
    table[3] = 7;
    if (table[0] + table[1] + table[2] + table[3] == 10) r = r | 4;
    if (msg[1] == 'e' && len(msg) == 3) r = r | 8;
    const char *one = names[1];
    if (len(names[2]) == 3 && one[0] == 'o') r = r | 16;
    if (*ptr_to_table == 2) r = r | 32;
    if (big / 1000 == 3000000) r = r | 64;
    buf[0] = 'x';
    if (buf[0] == 'x' && buf[7] == 0) r = r | 128;
    char *s = "literal";
    if (len(s) == 7 && len("abc") == 3) r = r | 256;
    int *p = &counter;
    *p = 1;
    if (counter == 1) r = r | 512;
    return r;
}
