//E<3:5>: Inline assembly `jmp %l1`: Unknown label in inline assembly
int main() {
    __asm__ goto ("jmp %l1" : : : : out);
out:
    return 0;
}
