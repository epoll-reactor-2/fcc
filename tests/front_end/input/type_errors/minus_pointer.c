//E<5:14>: Cannot apply `-` to pointer
int main() {
    int x = 1;
    int *p = &x;
    int *q = -p;
    return 0;
}
