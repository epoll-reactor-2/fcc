//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 4.000000
//       4:   | if t1 >= 0.000000 goto L6
//       5:   | jmp L13
//       6:   | float t2
//       7:   | float t3
//       8:   | t3 = 1.000000 / t1
//       9:   | t2 = t0 + t3
//      10:   | t0 = t2
//      11:   | t1 = t1 - 1.000000
//      12:   | jmp L4
//      13:   int t4
//      14:   t4 = t0 > 1000000.000000
//      15:   ret t4
int main() {
    float s = 0.0;

    for (float d = 4.0; d >= 0.0; d -= 1.0) {
        s = s + 1.0 / d;
    }

    return s > 1000000.0;
}
