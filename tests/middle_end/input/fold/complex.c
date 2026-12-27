//fun main():
//       0:   int t0
//       1:   t0 = 10000
//       2:   int t1
//       3:   t1 = 25000
//       4:   int t2
//       5:   t2 = 45000
//       6:   int t3
//       7:   t3 = 70000
//       8:   int t4
//       9:   t4 = 0
//      10:   int t5
//      11:   t5 = 0
//      12:   | int t6
//      13:   | t6 = 110
//      14:   | int t7
//      15:   | t7 = 111
//      16:   | if t5 < t7 goto L18
//      17:   | jmp L46
//      18:   | int t8
//      19:   | t8 = t0 * t5
//      20:   | int t9
//      21:   | t9 = t4 + t8
//      22:   | int t10
//      23:   | t10 = t0 + t1
//      24:   | int t11
//      25:   | t11 = t10 + 10
//      26:   | int t12
//      27:   | t12 = t11 + t2
//      28:   | int t13
//      29:   | t13 = t12 + 20
//      30:   | int t14
//      31:   | t14 = t13 + 30
//      32:   | int t15
//      33:   | t15 = t9 + t14
//      34:   | int t16
//      35:   | t16 = t15 - t5
//      36:   | t4 = t16 + t3
//      37:   | | if t0 != 0 goto L39
//      38:   | | jmp L44
//      39:   | | t0 = t0 - 1
//      40:   | | int t17
//      41:   | | t17 = t1 + t2
//      42:   | | t0 = t17 + t3
//      43:   | | jmp L37
//      44:   | t5 = t5 + 1
//      45:   | jmp L12
//      46:   ret t4
int main() {
    int a = 10000;
    int b = 15000 + a;
    int c = 20000 + b;
    int d = 25000 + c;
    int result = 0;

    for (int i = 0; i < 100 + 10 + 1; ++i) {
        result = result + a * i + (a + b + 10 + c + 20 + 30) - i + d;
        while (a) {
            --a;
            a = b + c + d;
        }
    }

    return result;
}