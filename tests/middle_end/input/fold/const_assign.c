//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   t1 = 2
//       4:   int t2
//       5:   t2 = 3
//       6:   int t3
//       7:   t3 = 4
//       8:   int t4
//       9:   t4 = 5
//      10:   int t5
//      11:   t5 = 6
//      12:   int t6
//      13:   t6 = 2
//      14:   int t7
//      15:   t7 = 6
//      16:   int t8
//      17:   t8 = 24
//      18:   int t9
//      19:   t9 = 120
//      20:   ret 720
int main() {
    int a = 1;
    int b = a + 1;
    int c = b + 1;
    int d = c + 1;
    int e = d + 1;
    int f = e + 1;
    return a * b * c * d * e * f;
}