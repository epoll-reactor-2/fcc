//fun fib(int t0, int t1):
//       0:   int t2
//       1:   t2 = 0
//       2:   int t3
//       3:   t3 = t0 + t1
//       4:   t0 = t1
//       5:   t1 = t3
//       6:   t2 = t2 + 1
//       7:   t3 = t0 + t1
//       8:   t0 = t1
//       9:   t1 = t3
//      10:   t2 = t2 + 1
//      11:   t3 = t0 + t1
//      12:   t0 = t1
//      13:   t1 = t3
//      14:   t2 = t2 + 1
//      15:   t3 = t0 + t1
//      16:   t0 = t1
//      17:   t1 = t3
//      18:   t2 = t2 + 1
//      19:   t3 = t0 + t1
//      20:   t0 = t1
//      21:   t1 = t3
//      22:   t2 = t2 + 1
//      23:   t3 = t0 + t1
//      24:   t0 = t1
//      25:   t1 = t3
//      26:   t2 = t2 + 1
//      27:   t3 = t0 + t1
//      28:   t0 = t1
//      29:   t1 = t3
//      30:   t2 = t2 + 1
//      31:   t3 = t0 + t1
//      32:   t0 = t1
//      33:   t1 = t3
//      34:   t2 = t2 + 1
//      35:   t3 = t0 + t1
//      36:   t0 = t1
//      37:   t1 = t3
//      38:   t2 = t2 + 1
//      39:   t3 = t0 + t1
//      40:   t0 = t1
//      41:   t1 = t3
//      42:   t2 = t2 + 1
//      43:   ret t1
//fun main():
//       0:   int t0
//       1:   t0 = call fib(1, 1)
//       2:   ret t0
int fib(int a, int b) {
    for (int i = 0; i < 10; ++i) {
        int c = a + b;
        a = b;
        b = c;
    }
    return b;
}

int main() {
    return fib(1, 1);
}
