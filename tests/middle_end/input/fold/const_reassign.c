//fun main():
//       0:   int t0
//       1:   t0 = 1
//       2:   int t1
//       3:   int t2
//       4:   t2 = 2
//       5:   t1 = 2
//       6:   t0 = 10
//       7:   int t3
//       8:   int t4
//       9:   t4 = 11
//      10:   t3 = 11
//      11:   int t5
//      12:   t5 = 22
//      13:   ret 22
int main() {
    int a = 1;
    int b = a + 1;
    a = 10;
    int c = a + 1;
    return b * c;
}
