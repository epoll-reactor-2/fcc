//22468
int for_continue(int n) {
    int s = 0;
    for (int i = 0; i < n; ++i) {
        if (i == 1) { continue; }
        s = s + 10;
    }
    return s;
}

int break_before_nested(int n) {
    int s = 0;
    int t = 0;
    for (int i = 0; i < n; ++i) {
        if (i == 2) { t = 100; break; }
        for (int j = 0; j < 3; ++j) { s = s + 1; }
        t = i;
    }
    return s * 1000 + t;
}

int two_breaks(int n) {
    int s = 0;
    for (int i = 0; i < n; ++i) {
        if (i == 7) { break; }
        s = s + i;
        if (s > 8) { break; }
    }
    return s;
}

int do_continue(int n) {
    int i = 0;
    int s = 0;
    do {
        ++i;
        s = s + 1;
        if (i >= n) { continue; }
        s = s + 10;
    } while (i < n);
    return s;
}

int nested(int n) {
    int s = 0;
    for (int i = 0; i < n; ++i) {
        if (i == 3) { break; }
        for (int j = 0; j < n; ++j) {
            if (j == i) { continue; }
            int k = 0;
            while (k < n) {
                ++k;
                if (k == 1) { continue; }
                if (k == 3) { break; }
                s = s + 1;
            }
            if (j == 2) { break; }
            s = s + 10;
        }
        s = s + 100;
    }
    return s;
}

int main() {
    return for_continue(4)
         + break_before_nested(8) * 3
         + two_breaks(10) * 5
         + do_continue(3) * 7
         + nested(4) * 11;
}
