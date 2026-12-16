//fun calc(int t0):
//       0:   int t3
//       1:   t3 = t0 + 2
//       2:   ret t3
//fun main():
//       0:   int t0
//       1:   t0 = call calc(40)
//       2:   ret t0
int calc(int a) {
    int unused = a * 1000;
    int t = a + 1;
    t = a + 2;
    int z = a - a;
    int w = 0;
    for (int i = 0; i < 3; ++i) {
        w = a * i;
    }
    return t + z * 7;
}

int main() {
    return calc(40);
}
