//fun main():
//       0:   int t0
//       1:   t0.0 = 1
//       2:   int t1
//       3:   t1.0 = 1
//       4:   int t2
//       5:   t2.0 = 0
//       6:   int t3
//       7:   int t4
//       8:   int t5
//       9:   t1.1 = 144
//      10:   ret t1.1
int main() {
    int a = 1;
    int b = 1;
    for (int i = 0; i < 10; ++i) {
        int c = a + b;
        a = b;
        b = c;
    }
    return b;
}
