//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 4.000000
//       4:   | if t1 >= 0.000000 goto L6
//       5:   | jmp L11
//       6:   | double t2
//       7:   | t2 = 1.000000 / t1
//       8:   | t0 = t0 + t2
//       9:   | t1 = t1 - 1.000000
//      10:   | jmp L4
//      11:   ret t0 > 1000000.000000
int main() {
    float s = 0.0;

    for (float d = 4.0; d >= 0.0; d -= 1.0) {
        s = s + 1.0 / d;
    }

    return s > 1000000.0;
}
