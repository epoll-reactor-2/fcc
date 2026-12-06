//1
int main() {
    int mem[4];
    mem[0] = 40;
    mem[1] = 20;
    mem[2] = 30;
    mem[3] = 10;
    int n = 4;

    for (int i = 0; i < n - 1; ++i) {
        // BUG: Incorrect associativity?...
        //      target: (n - i) - 1
        //      actual: n - (i - 1)
        for (int j = 0; j < (n - i) - 1; ++j) {
            if (mem[j] > mem[j + 1]) {
                int temp = mem[j];
                mem[j] = mem[j + 1];
                mem[j + 1] = temp;
            }
        }
    }

    return mem[0] == 10
        && mem[1] == 20
        && mem[2] == 30
        && mem[3] == 40;
}
