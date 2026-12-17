//1
int collatz(int n) {
    int steps = 0;

    while (n != 1) {
        if (n % 2 == 0) {
            n = n / 2;
        } else {
            n = 3 * n + 1;
        }
        ++steps;
    }

    return steps;
}

int main() {
    int known = 27;
    int steps = 0;

    while (known != 1) {
        if (known % 2 == 0) {
            known = known / 2;
        } else {
            known = 3 * known + 1;
        }
        ++steps;
    }

    return steps == collatz(27);
}
