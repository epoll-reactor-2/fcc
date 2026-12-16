//fun main():
//       0:   int t2
//       1:   t2.0 = 1 + 1
//       2:   int t4
//       3:   t4.0 = t2.0 + 1
//       4:   int t6
//       5:   t6.0 = t4.0 + 1
//       6:   int t8
//       7:   t8.0 = t6.0 + 1
//       8:   int t9
//       9:   t9.0 = t8.0 + 1
//      10:   ret t9.0
int main() {
    int a = 1;
    int b = a + 1;
    int c = b + 1;
    int d = c + 1;
    int e = d + 1;
    return e + 1;
}