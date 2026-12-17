//1105
int primes(int n) {
    int sieve[100];
    int count = 0;

    for (int i = 0; i < 100; ++i) {
        sieve[i] = 1;
    }

    for (int i = 2; i < n; ++i) {
        if (sieve[i]) {
            ++count;
            for (int j = i * 2; j < n; j += i) {
                sieve[j] = 0;
            }
        }
    }
    return count;
}

int main() {
    int mem[5];
    int sum = 0;

    for (int i = 0; i < 5; ++i) {
        mem[i] = i * 2;
    }
    for (int i = 0; i < 5; ++i) {
        mem[i] = mem[i] + mem[4 - i];
    }
    for (int i = 0; i < 5; ++i) {
        sum = sum + mem[i];
    }
    return sum * 20 + primes(100);
}
