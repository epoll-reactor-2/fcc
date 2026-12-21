//E<5:14>: Operands of conditional operator have different types: int* and int
int main() {
    int *p = 0;
    int x = 1;
    return x ? p : x;
}
