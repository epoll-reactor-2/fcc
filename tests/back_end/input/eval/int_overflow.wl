//323395598
int main() {
    int acc = 1;
    int i = 0;
    int bump = 7;

    while (i < 20) {
        acc = acc * 3 + bump;
        i = i + 1;
    }

    int j = 0;
    int extra = 0;

    while (j < 5) {
        extra = extra + acc / 3 - j;
        j = j + 1;
    }

    return acc + extra;
}
