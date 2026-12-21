//E<3:9>: Nested functions are not supported
int main() {
    int inner() {
        return 0;
    }
    return inner();
}
