//21
/* GNU syntax, which programs use without checking for GCC. */
__extension__ typedef long long wide_t;
static int helper(int x) __attribute__((unused));
static int helper(int x) { return x; }
extern int renamed(int) __asm__("renamed");
int renamed(int x) { return x * 2; }
struct __attribute__((packed)) point { int x; int y; } __attribute__((aligned(4)));

int classify(int v) {
    switch (v) {
    case 1:
        v = v + 10;
        __attribute__((fallthrough));
    case 2:
        return v;
    }
    if (__builtin_expect(v < 0, 0))
        return -1;
    return 0;
}

int main(void) {
    int * __restrict__ p = 0;
    int unused_var __attribute__((unused)) = 3;
    wide_t w = __extension__ 5;
    return classify(1) + renamed(2) + (int) w + (p == 0);
}
