//W<20:5>: Variable `v` is never used
//W<19:5>: Variable `w` is never used
//W<14:38>: Variable `b` is never used
//W<12:1>: Function `fn_plain` is never used
//W<8:1>: Variable `g_plain` is never used
static int g_unused __attribute__((unused)) = 1;
__attribute__((unused)) static int g_spec = 2;
static int g_plain = 3;
static void proto(void) __attribute__((unused));
static void proto(void) {}
__attribute__((__unused__)) static int fn_spec(void) { return 0; }
static int fn_plain(void) { return 0; }
static int (*fp)(void) __attribute__((unused));
int f(int a __attribute__((unused)), int b) {
    int x __attribute__((unused));
    int y __attribute__((unused, aligned(8))) = 1;
    __attribute__((unused)) int z1, z2;
    int *p __attribute__((unused));
    int w;
    int v __attribute__((aligned(4)));
    return 0;
}
int main(void) { return f(1, 2); }
