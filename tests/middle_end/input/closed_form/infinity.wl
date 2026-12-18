//fun main():
//       0:   float t0
//       1:   t0 = 0.000000
//       2:   float t1
//       3:   t1 = 4.000000
//       4:   | int t2
//       5:   | t2 = t1 >= 0.000000
//       6:   | if t2 != 0 goto L8
//       7:   | jmp L15
//       8:   | float t3
//       9:   | float t4
//      10:   | t4 = 1.000000 / t1
//      11:   | t3 = t0 + t4
//      12:   | t0 = t3
//      13:   | t1 = t1 - 1.000000
//      14:   | jmp L4
//      15:   int t5
//      16:   t5 = t0 > 1000000.000000
//      17:   ret t5
int main() {
    float s = 0.0;

    for (float d = 4.0; d >= 0.0; d -= 1.0) {
        s = s + 1.0 / d;
    }

    return s > 1000000.0;
}
