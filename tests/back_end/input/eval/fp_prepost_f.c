//0

int main(void) {
    volatile float x = 1.0;
    float a = ++x, b = x++;
    return !(a == 2.0 && b == 2.0 && x == 3.0);
}
