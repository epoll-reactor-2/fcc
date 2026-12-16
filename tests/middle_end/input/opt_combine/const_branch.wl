//fun main():
//       0:   ret 61
int main() {
    int debug = 0;
    int x = 10;
    int r = 0;
    if (debug != 0) {
        r = x * 100;
    } else {
        r = x + 1;
    }
    for (int i = 0; i < 5; ++i) {
        if (debug != 0) {
            r = r + 1000;
        }
        r = r + x;
    }
    return r;
}
