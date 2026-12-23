//fun f(int t0):
//       0:   int t7
//       1:   int t10
//       2:   t10 = t0 << 3
//       3:   t7 = t10 << 2
//       4:   ret t7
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
