//E<4:16>: Arithmetic operations on vectors are not supported
typedef int v4si __attribute__((vector_size(16)));
int f(v4si a, v4si b) {
    v4si c = a + b;
    return c[0];
}
