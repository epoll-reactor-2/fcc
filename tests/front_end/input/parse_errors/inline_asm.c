//E<3:5>: Inline assembly `movl $1, %%eax` is not supported, only empty template, fences and `pause` are
int main() {
    __asm__ volatile ("movl $1, %%eax" : : : "eax");
    return 0;
}
