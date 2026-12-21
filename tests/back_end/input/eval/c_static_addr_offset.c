//211
/* Static initializers with address plus constant. */
struct msg { const char *name; const char *sig; const int **types; };
static const int a = 1, b = 2, c = 3;
static const int *types[] = { &a, &b, &c, &a };
static const struct msg msgs[] = {
    { "x", "n", types + 1 },
    { "y", "n", types + 3 },
};
static const char *tail = "hello" + 2;
int main(void) { return **msgs[0].types * 100 + **msgs[1].types * 10 + (tail[0] == 'l'); }
