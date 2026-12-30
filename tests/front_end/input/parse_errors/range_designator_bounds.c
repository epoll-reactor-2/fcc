//E<2:17>: Designator index out of bounds
int a[4] = { 1, [1 ... 4] = 2 };
int main() {
    return a[0];
}
