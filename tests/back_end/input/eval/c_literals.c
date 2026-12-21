//1001747
/* Integer constants in different bases, character
   and string escape sequences. */
int main() {
    int hex = 0x1F;
    int oct = 017;
    int suffixed = 100L + 2u * 0;
    char nl = '\n';
    char a = '\x41';
    char zero = '\0';
    char quote = '\'';
    char str[] = "a\tb\\";
    float exp = 1e2;
    float half = .5f;
    int r = hex + oct * 100 + suffixed * 10000;
    r = r + nl + a + zero + quote + str[1] + str[3];
    if (exp == 100.0 && half == 0.5)
        r = r + 1;
    return r;
}
