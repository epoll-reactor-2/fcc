//0

int main(void) {
    volatile double x = 1.0;
    double a = ++x, b = x++;
    return !(a == 2.0 && b == 2.0 && x == 3.0);
}
