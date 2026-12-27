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
//       2:   int * t1
//       3:   t1 = &next.calls.2
//       4:   int t2
//       5:   t2 = *t1 + 1
//       6:   *t0 = t2
//       7:   int * t3
//       8:   t3 = &next.calls.2
//       9:   int * t4
//      10:   t4 = &counter
//      11:   int t5
//      12:   t5 = *t3 + *t4
//      13:   int * t6
//      14:   t6 = &table
//      15:   int t7
//      16:   t7 = 1 * 4
//      17:   int * t8
//      18:   t8 = t6 + t7
//      19:   int t9
//      20:   t9 = t5 + *t8
//      21:   int * t10
//      22:   t10 = &defined_elsewhere
//      23:   ret t9 + *t10
//fun main():
//       0:   char * t0
//       1:   t0 = &.L.str.3
//       2:   int * t1
//       3:   t1 = &counter
//       4:   int * t2
//       5:   t2 = &second
//       6:   int * t3
//       7:   t3 = *t2
//       8:   *t1 = *t1 + *t3
//       9:   char * t4
//      10:   t4 = &buf
//      11:   char * t5
//      12:   t5 = t4 + 0
//      13:   char * t6
//      14:   t6 = t0 + 0
//      15:   *t5 = *t6
//      16:   int t7
//      17:   t7 = call next()
//      18:   long * t8
//      19:   t8 = &big
//      20:   int t9
//      21:   t9 = *t8
//      22:   int t10
//      23:   t10 = t7 + t9
//      24:   int * t11
//      25:   t11 = &table
//      26:   int t12
//      27:   t12 = 2 * 4
//      28:   int * t13
//      29:   t13 = t11 + t12
//      30:   ret t10 + *t13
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
