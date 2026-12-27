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
//       9:   | if t3 < 10 goto L11
//      10:   | jmp L16
//      11:   | t4 = *t1
//      12:   | t2 = t2 + t4
//      13:   | *t1 = t3
//      14:   | t3 = t3 + 1
//      15:   | jmp L9
//      16:   ret t2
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
