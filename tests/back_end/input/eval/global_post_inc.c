//0
/* Post-increment of global pointer gives value of the pointed
   type: `*gp++` of `char *gp` loads one byte (as c4 hashes
   identifiers), not as much as the destination holds. */
char *gp;
int *gip;
long gl;

int main() {
    char s[4] = {'x', 'y', 'z', 0};
    int a[3] = {11, 22, 33};
    long l = 0;
    int i = 0;

    gp = s;
    l = *gp++;
    if (l != 'x') return 1;
    if (*gp != 'y') return 2;

    gp = s;
    i = *gp++;
    if (i != 'x') return 3;

    gp = s;
    gl = *gp++;
    if (gl != 'x') return 4;

    gip = a;
    l = *gip++;
    if (l != 11) return 5;
    if (*gip != 22) return 6;

    gp = s;
    l = *gp++ + 1;
    if (l != 'y') return 7;

    /* Hash of identifier, as in c4. */
    gp = s;
    gl = *gp++;
    while (*gp)
        gl = gl * 147 + *gp++;
    if (gl != ('x' * 147 + 'y') * 147 + 'z') return 8;
    return 0;
}
