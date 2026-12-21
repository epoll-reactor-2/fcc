//E<5:5>: Case labels inside nested statements are not supported
int main() {
    switch (1) {
    case 1: {
    case 2:
        break;
    }
    }
    return 0;
}
