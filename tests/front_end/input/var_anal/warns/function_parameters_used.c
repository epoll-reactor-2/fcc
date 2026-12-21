//W<2:14>: Variable `b` is never used
int f(int a, int b) {
    ++a;
    return a;
}

int main() {
    return f(0, 1);
}
