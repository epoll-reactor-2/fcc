//E<5:30>: Cannot apply `+` to float and int
int main() {
    float f =  0.0;
    _Bool b = 1;
    /* ??? */ int result = f + b;
    return 0;
}
