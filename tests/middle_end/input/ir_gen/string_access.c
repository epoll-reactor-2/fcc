//fun main():
//       0:   char t0[4]
//       1:   char * t1
//       2:   t1 = t0 + 0
//       3:   *t1 = 'a'
//       4:   char * t2
//       5:   t2 = t0 + 1
//       6:   *t2 = 'b'
//       7:   char * t3
//       8:   t3 = t0 + 2
//       9:   *t3 = 'c'
//      10:   char * t4
//      11:   t4 = t0 + 3
//      12:   *t4 = '\0'
//      13:   char * t5
//      14:   t5 = t0 + 0
//      15:   *t5 = 'a'
//      16:   char * t6
//      17:   t6 = t0 + 1
//      18:   *t6 = 'b'
//      19:   char * t7
//      20:   t7 = t0 + 2
//      21:   char * t8
//      22:   t8 = t0 + 1
//      23:   *t7 = *t8
//      24:   ret 0
int main() {
    char str[] = "abc";
    str[0] = 'a';
    str[1] = 'b';
    str[2] = str[1];
    return 0;
}