//60
int main() {
    int mem[4];
    for (int i = 0; i < 4; ++i) {
        mem[i] = i * 10;
    }
    return mem[0] + mem[1] + mem[2] + mem[3];
}
