//W<12:5>: Expression result is unused
//W<14:5>: Expression result is unused
//W<15:7>: Expression result is unused
//W<21:12>: Expression result is unused
int f(void) { return 1; }
int main(void) {
    int a = 1;
    int b = 2;
    int c[4] = {0};
    int i = 0;
    int k = 0;
    a;
    (void) b;
    c[i];
    a + 1;
    (void) (a + 1);
    k = (a, f());
    f();
    i++;
    (void) f();
    if (a) a; else (void) a;
    for (i; i < 2; i++) ;
    return c[i] + k;
}
