//E<5:30>: Cannot apply `+` to int and float
int main() {
    _Bool b = 1;
    float f =  0.0;
    /* ??? */ int result = b + f;
    return 0;
}
