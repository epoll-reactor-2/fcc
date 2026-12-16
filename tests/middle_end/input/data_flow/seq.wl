//fun main():
//       0:   int t0
//       1:   t0.0 = 1 + 1
//       2:   t0.1 = t0.0 + 1
//       3:   t0.2 = t0.1 + 1
//       4:   t0.3 = t0.2 + 1
//       5:   t0.4 = t0.3 + 1
//       6:   ret t0.4
int main() {
    int a = 1;
    ++a;
    ++a;
    ++a;
    ++a;
    ++a;
    return a;
}