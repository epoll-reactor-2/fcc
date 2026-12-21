//7523
/* Tentative definitions (C11, 6.9.2). */
struct wi { const char *name; int version; };
static const struct wi iface;
static const struct wi *ref = &iface;
static const struct wi iface = { "x", 7 };
int counter;
int counter = 5;
int twice;
int twice;
static int arr[3];
static int arr[3] = { 1, 2, 3 };
int main(void) {
    twice = 2;
    return ref->version * 1000 + counter * 100 + twice * 10 + arr[2];
}
