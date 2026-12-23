//fun main():
//       0:   int t0
//       1:   t0 = 10
//       2:   int * t1
//       3:   t1 = &t0
//       4:   int t2
//       5:   t2 = 0
//       6:   int t3
//       7:   t3 = 0
//       8:   int t4
//       9:   int t5
//      10:   | if t3 < 10 goto L12
//      11:   | jmp L18
//      12:   | t4 = *t1
//      13:   | t5 = t2 + t4
//      14:   | t2 = t5
//      15:   | *t1 = t3
//      16:   | t3 = t3 + 1
//      17:   | jmp L10
//      18:   ret t2
int main() {
    int a = 10;
    int *p = &a;
    int result = 0;

    for (int i = 0; i < 10; ++i) {
        int x = *p;
        result = result + x;
        *p = i;
    }

    return result;
}
