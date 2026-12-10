//108
int main() {
    char *s = "Hello";
    char *p = &s[2];
    int c = *p;
    char d = s[4];
    int e = d;
    return c + e - 111;
}
