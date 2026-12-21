//81011
/* Mutual recursion requires prototypes. */
int is_odd(int n);

int is_even(int n) {
    if (n == 0)
        return 1;
    return is_odd(n - 1);
}

int is_odd(int n) {
    if (n == 0)
        return 0;
    return is_even(n - 1);
}

static inline int square(const int x);

int main(void) {
    return is_even(10) + is_odd(7) * 10 + is_even(3) * 100 + square(9) * 1000;
}

static inline int square(const int x) {
    return x * x;
}
