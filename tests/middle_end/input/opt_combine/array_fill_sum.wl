//fun main():
//       0:   ret 116
int main() {
    int mem[8];
    int sum = 0;

    for (int i = 0; i < 8; ++i) {
        mem[i] = i * i - 3;
    }
    for (int i = 0; i < 8; ++i) {
        sum += mem[i];
    }
    return sum;
}
