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
//      10:   int t6
//      11:   | t4 = t3 < 10
//      12:   | if t4 != 0 goto L14
//      13:   | jmp L20
//      14:   | t5 = *t1
//      15:   | t6 = t2 + t5
//      16:   | t2 = t6
//      17:   | *t1 = t3
//      18:   | t3 = t3 + 1
//      19:   | jmp L11
//      20:   ret t2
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
