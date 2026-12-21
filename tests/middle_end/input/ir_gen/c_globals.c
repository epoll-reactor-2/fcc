//global counter[4] = 05 00 00 00
//global big[8] static = 00 5e d0 b2 00 00 00 00
//global table[16] = 01 00 00 00 fe ff ff ff 00 00 00 00 00 00 00 00
//global names[16] = &.L.str.0 &.L.str.1
//global .L.str.0[5] static const = 7a 65 72 6f 00
//global .L.str.1[4] static const = 6f 6e 65 00
//global second[8] = &table + 4
//global buf[3] static
//global defined_elsewhere[0] extern
//global next.calls.2[4] static = 00 00 00 00
//global .L.str.3[8] static const = 6c 69 74 65 72 61 6c 00
//fun next():
//       0:   int * t0
//       1:   t0 = &next.calls.2
//       2:   int t1
//       3:   int * t2
//       4:   t2 = &next.calls.2
//       5:   t1 = *t2 + 1
//       6:   *t0 = t1
//       7:   int t3
//       8:   int t4
//       9:   int t5
//      10:   int * t6
//      11:   t6 = &next.calls.2
//      12:   int * t7
//      13:   t7 = &counter
//      14:   t5 = *t6 + *t7
//      15:   int * t8
//      16:   t8 = &table
//      17:   int t9
//      18:   t9 = 1 * 4
//      19:   int * t10
//      20:   t10 = t8 + t9
//      21:   t4 = t5 + *t10
//      22:   int * t11
//      23:   t11 = &defined_elsewhere
//      24:   t3 = t4 + *t11
//      25:   ret t3
//fun main():
//       0:   char * t0
//       1:   char * t1
//       2:   t1 = &.L.str.3
//       3:   t0 = t1
//       4:   int * t2
//       5:   t2 = &counter
//       6:   int * t3
//       7:   t3 = &second
//       8:   int * t4
//       9:   t4 = *t3
//      10:   *t2 = *t2 + *t4
//      11:   char * t5
//      12:   t5 = &buf
//      13:   char * t6
//      14:   t6 = t5 + 0
//      15:   char * t7
//      16:   t7 = t0 + 0
//      17:   *t6 = *t7
//      18:   int t8
//      19:   int t9
//      20:   int t10
//      21:   t10 = call next()
//      22:   long * t11
//      23:   t11 = &big
//      24:   int t12
//      25:   t12 = *t11
//      26:   t9 = t10 + t12
//      27:   int * t13
//      28:   t13 = &table
//      29:   int t14
//      30:   t14 = 2 * 4
//      31:   int * t15
//      32:   t15 = t13 + t14
//      33:   t8 = t9 + *t15
//      34:   ret t8
int counter = 5;
static long big = 3000000000L;
int table[4] = { 1, -2 };
const char *names[] = { "zero", "one" };
int *second = &table[1];
static char buf[3];
extern int defined_elsewhere;

int next(void) {
    static int calls = 0;
    calls = calls + 1;
    return calls + counter + table[1] + defined_elsewhere;
}

int main() {
    char *s = "literal";
    counter += *second;
    buf[0] = s[0];
    return next() + (int) big + table[2];
}
