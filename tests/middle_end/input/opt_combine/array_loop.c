//fun main():
//       0:   ret 63
int main() {
    int w[4];
    w[0] = 3;
    w[1] = 5;
    w[2] = 7;
    w[3] = 11;
    int scale = w[1] - w[0];
    int r = 0;
    for (int i = 0; i < 4; ++i) {
        r = r + w[i] * scale;
    }
    return r + w[3];
}
