//11
int len(char *s) {
    int n = 0;
    while (s[n]) {
        ++n;
    }
    return n;
}

int main() {
    char *s = "Hello world";
    return len(s);
}
