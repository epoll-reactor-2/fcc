//E<3:5>: Inline assembly statements are not supported
int main() {
    __asm__ volatile ("nop");
    return 0;
}
