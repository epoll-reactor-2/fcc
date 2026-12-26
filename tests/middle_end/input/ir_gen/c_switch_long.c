//fun main():
//       0:   unsigned long t0
//       1:   unsigned long t1
//       2:   t1 = 1152921504606846976
//       3:   t0 = t1
//       4:   unsigned long t2
//       5:   t2 = t0
//       6:   if t2 == 1152921504606846976 goto L11
//       7:   if t2 == 4294967294 goto L12
//       8:   if t2 == 4294967295 goto L13
//       9:   if t2 == 1099511627775 goto L14
//      10:   jmp L15
//      11:   | ret 1
//      12:   | ret 2
//      13:   | ret 3
//      14:   | ret 4
//      15:   | ret 5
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
