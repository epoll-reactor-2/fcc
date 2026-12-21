//26
/* Function is declared again after its definition. */
static int f(int x) { return x + 1; }
static int f(int x);
int g(void);
int g(void) { return f(1); }
int g(void);
int main(void) { return g() * 10 + f(5); }
