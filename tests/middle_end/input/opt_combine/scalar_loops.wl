//fun main():
//       0:   ret 95
int main() {
    int a = 2;
    int b = 3;
    int r1 = 0;
    int r2 = 0;
    for (int i = 0; i < 10; ++i) {
        r1 += a + b;
        r2 += i;
    }
    return r1 + r2;
}
