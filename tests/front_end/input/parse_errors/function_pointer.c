//E<2:15>: Function pointers and parenthesized declarators are not supported
int apply(int (*fn)(int), int x) {
    return fn(x);
}
