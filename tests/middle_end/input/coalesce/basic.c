//fun main():
//       0:   int t0
//       1:   t0 = 2
//       2:   int t1
//       3:   t1 = 3
//       4:   int t2
//       5:   t2 = 4
//       6:   int t3
//       7:   int t4
//       8:   t4 = t0 + t1
//       9:   t3 = t4 + t2
//      10:   int t5
//      11:   t5 = t3 + t0
//      12:   int t6
//      13:   t6 = t5 + t1
//      14:   ret t6 + t2
int main() {
    int a = 2;
    int b = 3;
    int c = 4;
    int s = a + b + c;
    return s + a + b + c;
}
