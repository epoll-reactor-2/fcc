//E<4:15>: Comma operators in this context are not supported
int main() {
    int a = 1;
    int b = (a, 2);
    return b;
}
