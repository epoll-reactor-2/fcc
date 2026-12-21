//4321400
/* sizeof of array members and of rows of multidimensional arrays. */
struct c { int a[100]; char b[7][3]; struct c *next; };
int main(void) {
    struct c x, *p = &x;
    return (int) (sizeof (x.a) + sizeof (p->b) * 1000 + sizeof x.b[1] * 100000 + sizeof (p->a[0]) * 1000000);
}
