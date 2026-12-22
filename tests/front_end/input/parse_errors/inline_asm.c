//E<3:5>: Labels of `asm goto` are not supported
int main() {
    __asm__ goto ("jmp %l0" : : : : out);
out:
    return 0;
}
