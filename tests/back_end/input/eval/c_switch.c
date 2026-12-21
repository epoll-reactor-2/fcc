//18932
/* switch: fall through, default in the middle,
   break and continue inside of loops. */
int classify(int x) {
    int r = 0;
    switch (x) {
    case 0:
        r = 100;
        break;
    case 1:
    case 2:
        r = r + 10;
        /* Fall through. */
    default:
        r = r + 1;
        break;
    case 5:
        r = 50;
    }
    return r;
}

int sum_skipping(int n) {
    int s = 0;
    for (int i = 0; i < n; ++i) {
        switch (i % 4) {
        case 0:
            continue;
        case 3:
            s = s + 1000;
            break;
        default:
            s = s + i;
        }
        s = s + 1;
    }
    return s;
}

int nested(int a, int b) {
    switch (a) {
    case 1:
        switch (b) {
        case 1:
            return 11;
        default:
            break;
        }
        return 10;
    case 2:
        return 20;
    }
    return 0;
}

int by_char(char c) {
    switch (c) {
    case 'a': return 1;
    case 'b': return 2;
    case '\n': return 3;
    }
    return 4;
}

int main() {
    return classify(0) + classify(1) * 2 + classify(2) * 3
         + classify(5) * 4 + classify(7) * 5
         + sum_skipping(10) * 7
         + nested(1, 1) + nested(1, 2) + nested(2, 0) + nested(3, 3)
         + by_char('a') + by_char('b') * 10 + by_char('\n') * 100 + by_char('z') * 1000;
}
