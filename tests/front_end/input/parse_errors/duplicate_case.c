//E<6:5>: Duplicate case value 1
int main() {
    switch (1) {
    case 1:
        break;
    case 2 - 1:
        break;
    }
    return 0;
}
