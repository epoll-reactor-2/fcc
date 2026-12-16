//fun f(int t0):
//       0:   int t8
//       1:   int t12
//       2:   t12 = t0 << 3
//       3:   | t8 = t12 << 2
//       4:   ret t8
//fun main():
//       0:   int t0
//       1:   t0 = call f(5)
//       2:   ret t0
int f(int x) {
    int zero = x - x;
    int y = x * 1 + zero;
    if (zero != 0) {
        y = y * 1000;
    }
    int s = 0;
    for (int i = 0; i < 4; ++i) {
        s = s + y * 8;
    }
    return s;
}

int main() {
    return f(5);
}
