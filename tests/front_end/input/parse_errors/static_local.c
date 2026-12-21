//E<3:16>: Static local variables are not supported
int next() {
    static int n = 0;
    return ++n;
}
