//E<4:5>: Switch condition must have integer type, got float
int main() {
    float f = 1.0;
    switch (f) {
    case 1:
        return 1;
    }
    return 0;
}
