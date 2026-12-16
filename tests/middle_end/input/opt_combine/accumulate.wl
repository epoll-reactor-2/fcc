//fun main():
//       0:   ret 605
int main() {
    int base = 7;
    int scale = base * 3;
    int limit = scale - 11;
    int sum = 0;
    for (int i = 0; i < limit; ++i) {
        int offset = base + scale;
        int step = offset * 2;
        sum = sum + step + i;
    }
    if (limit > 100) {
        sum = 0;
    }
    return sum;
}
