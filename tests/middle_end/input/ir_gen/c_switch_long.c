//fun main():
//       0:   unsigned long t0
//       1:   t0 = 1152921504606846976
//       2:   unsigned long t1
//       3:   t1 = t0
//       4:   if t1 == 1152921504606846976 goto L9
//       5:   if t1 == 4294967294 goto L10
//       6:   if t1 == 4294967295 goto L11
//       7:   if t1 == 1099511627775 goto L12
//       8:   jmp L13
//       9:   | ret 1
//      10:   | ret 2
//      11:   | ret 3
//      12:   | ret 4
//      13:   | ret 5
int main () {
    unsigned long long x = 0x1000000000000000L;
    switch (x) {
    case 0x1000000000000000L:
        return 1;
    case 0xFFFFFFFE:
        return 2;
    case 0xFFFFFFFF:
        return 3;
    case 0xFFFFFFFFFF:
        return 4;
    default:
        return 5;
    }
}
