//0

int main(void) {
    volatile long double x = 1.0;
    long double a = ++x, b = x++;
    return !(a == 2.0 && b == 2.0 && x == 3.0);
}
