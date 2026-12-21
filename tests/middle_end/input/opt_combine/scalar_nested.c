//fun main():
//       0:   ret 2800
int main() {
    int r = 0;
    for (int i = 0; i < 10; ++i) {
        for (int j = 0; j < 20; ++j) {
            r += i + j;
        }
    }
    return r;
}
