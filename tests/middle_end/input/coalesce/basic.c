//fun main():
//       0:   int t0
//       1:   t0 = 2
//       2:   int t1
//       3:   t1 = 3
//       4:   int t2
//       5:   t2 = 4
//       6:   int t3
//       7:   int t5
//       8:   t5 = t0 + t1
//       9:   t3 = t5 + t2
//      10:   int t6
//      11:   int t7
//      12:   int t8
//      13:   t8 = t3 + t0
//      14:   t7 = t8 + t1
//      15:   t6 = t7 + t2
//      16:   ret t6
int main() {
    int a = 2;
    int b = 3;
    int c = 4;
    int s = a + b + c;
    return s + a + b + c;
}
