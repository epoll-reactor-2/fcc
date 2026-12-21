//3
int main() {
    char *s = "Hello, World";
    int upper = 0;
    for (int i = 0; s[i] != 0; ++i) {
        if (s[i] >= 65 && s[i] <= 90) {
            ++upper;
        }
    }
    return upper + (s[5] == 44);
}
