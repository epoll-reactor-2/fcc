//fun f_1():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   int t3
//       4:   int t4
//       5:   t3 = 1000 + 100
//       6:   t2 = t3 + 10
//       7:   t1 = t2 + 1
//       8:   t0 = t1
//       9:   t4 = 0
//      10:   | if t4 < t0 goto L12
//      11:   | jmp L15
//      12:   | t0 = t0 - 1
//      13:   | t4 = t4 << 1
//      14:   | jmp L10
//      15:   ret
//fun f_2():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   int t3
//       4:   int t4
//       5:   t3 = 1 + 2
//       6:   t2 = t3 + 3
//       7:   t1 = t2 + 4
//       8:   t4 = call f_2()
//       9:   t0 = t1 + t4
//      10:   ret t0
//fun main():
//       0:   ret 0
void f_1() {
    int initial = 1000 + 100 + 10 + 1;
    for (int i = 0; i < initial; i <<= 1) {
        --initial;
    }
}

int f_2() {
   return 1 + 2 + 3 + 4 + f_2(); 
}

int main() {
    return 0;
}
