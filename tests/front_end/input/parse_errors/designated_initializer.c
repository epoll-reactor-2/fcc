//E<3:18>: Designated initializers are not supported
int main() {
    int a[3] = { [1] = 5 };
    return a[1];
}
