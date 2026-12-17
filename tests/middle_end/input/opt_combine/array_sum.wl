//fun main():
//       0:   ret 10
int main() {
    int mem[5];
    mem[0] = 0;
    mem[1] = 1;
    mem[2] = 2;
    mem[3] = 3;
    mem[4] = 4;

    int sum = 0;
    for (int i = 0; i < 5; ++i) {
        sum += mem[i];
    }
    return sum;
}
