//fun main():
//       0:   ret 25
int main() {
    int sieve[100];
    int count = 0;

    for (int i = 0; i < 100; ++i) {
        sieve[i] = 1;
    }

    for (int i = 2; i < 100; ++i) {
        if (sieve[i]) {
            ++count;
            for (int j = i * 2; j < 100; j += i) {
                sieve[j] = 0;
            }
        }
    }
    return count;
}
