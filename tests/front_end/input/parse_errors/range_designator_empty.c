//E<2:14>: Empty index range in initializer
int a[4] = { [3 ... 1] = 2 };
int main() {
    return a[0];
}
