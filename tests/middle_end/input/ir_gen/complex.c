//fun main():
//       0:   int t0
//       1:   t0 = 0
//       2:   int t1
//       3:   t1 = 1
//       4:   int t2
//       5:   t2 = 2
//       6:   int t3
//       7:   t3 = 3
//       8:   int t4
//       9:   t4 = 4
//      10:   int t5
//      11:   t5 = 5
//      12:   int t6
//      13:   int t7
//      14:   t7 = 123 * 456
//      15:   int t8
//      16:   t8 = 2 * t1
//      17:   int t9
//      18:   t9 = t8 / t0
//      19:   t6 = t7 << t9
//      20:   | int t10
//      21:   | t10 = t3 + t4
//      22:   | int t11
//      23:   | t11 = t5 / t0
//      24:   | int t12
//      25:   | t12 = t11 % t1
//      26:   | int t13
//      27:   | t13 = t10 + t12
//      28:   | if t6 < t13 goto L30
//      29:   | jmp L72
//      30:   | | int t14
//      31:   | | t14 = t1 + t2
//      32:   | | int t15
//      33:   | | t15 = t14 + t3
//      34:   | | int t16
//      35:   | | t16 = t15 < 100
//      36:   | | int t17
//      37:   | | t17 = t0 & t16
//      38:   | | if t17 != 0 goto L40
//      39:   | | jmp L42
//      40:   | | t1 = t1 + 1
//      41:   | | jmp L30
//      42:   | | int t18
//      43:   | | t18 = t3 + t4
//      44:   | | int t19
//      45:   | | t19 = t18 + t1
//      46:   | | int t20
//      47:   | | t20 = t19 + 1
//      48:   | | int t21
//      49:   | | t21 = t20 + 2
//      50:   | | if t21 != 0 goto L42
//      51:   | | if t3 != 0 goto L53
//      52:   | | jmp L67
//      53:   | | | if 1 != 0 goto L55
//      54:   | | | jmp L59
//      55:   | | | | if 0 != 0 goto L57
//      56:   | | | | jmp L58
//      57:   | | | | ret 666
//      58:   | | | jmp L66
//      59:   | | | | if 2 != 0 goto L61
//      60:   | | | | jmp L63
//      61:   | | | | ret 777
//      62:   | | | | jmp L66
//      63:   | | | | | if 3 != 0 goto L65
//      64:   | | | | | jmp L66
//      65:   | | | | | ret 888
//      66:   | | jmp L70
//      67:   | | | if 4 != 0 goto L69
//      68:   | | | jmp L70
//      69:   | | | ret 999
//      70:   | t6 = t6 + 1
//      71:   | jmp L20
//      72:   ret 0
int main() {
    int a = 0;
    int b = 1;
    int c = 2;
    int d = 3;
    int e = 4;
    int f = 5;
    
    for (int i = 123 * 456 << 2 * b / a; i < d + e + (f / a) % b; ++i) {
        while (a & b + c + d < 100) {
            ++b;
        }
        do {
        
        } while (d + e + b + 1 + 2);
        
        if (d) {
            if (1) {
                if (0) {
                    return 666;
                }
            } else {
                if (2) {
                    return 777;
                } else {
                    if (3) {
                        return 888;
                    }
                }
            }
        } else {
            if (4) {
                return 999;
            }
        }
    }

    return 0;
}