//fun f_1():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   int t3
//       4:   t1 = 1000 + 100
//       5:   t2 = t1 + 10
//       6:   t0 = t2 + 1
//       7:   t3 = 0
//       8:   | if t3 < t0 goto L10
//       9:   | jmp L13
//      10:   | t0 = t0 - 1
//      11:   | t3 = t3 << 1
//      12:   | jmp L8
//      13:   ret
//fun f_2():
//       0:   int t0
//       1:   int t1
//       2:   int t2
//       3:   int t3
//       4:   t0 = 1 + 2
//       5:   t1 = t0 + 3
//       6:   t2 = t1 + 4
//       7:   t3 = call f_2()
//       8:   ret t2 + t3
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
