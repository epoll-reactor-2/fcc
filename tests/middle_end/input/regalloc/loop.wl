//fun main: 4 integer, 4 floating point registers, 3 spills, 3 reloads
//  t0   int   [  8,  20] weight 10   #reg3
//  t1   int   [  9,  20] weight 6    #reg2
//  t2   int   [ 10,  19] weight 4    spilled
//  t3   int   [ 10,  19] weight 4    spilled
//  t4   int   [ 10,  19] weight 4    spilled
//  t5   int   [ 10,  19] weight 4    #reg1
//  t6   int   [ 10,  19] weight 4    #reg0
//  t7   int   [ 20,  21] weight 2    #reg0
//fun main():
//       0:   int #reg3
//       4:   int t2
//       8:   int t3
//       9:   int t4
//      10:   int #reg1
//      11:   int #reg0
//      19:   int #reg0
//       2:   int #reg2
//       1:   #reg3 = 0
//       3:   #reg2 = 0
//       5:   | #reg4 = #reg2 >= #reg3
//            | spill #reg4 -> t2
//            | reload #reg4 <- t2
//       6:   | if #reg4 != 0 goto L12
//       7:   | jmp L20
//      12:   | #reg0 = 32 << 2
//      13:   | #reg1 = 23 & #reg0
//      14:   | #reg4 = #reg3 & #reg1
//            | spill #reg4 -> t4
//            | reload #reg5 <- t4
//      15:   | #reg4 = #reg5 | 5
//            | spill #reg4 -> t3
//            | reload #reg4 <- t3
//      16:   | #reg2 = #reg4
//      17:   | #reg3 = #reg3 - 1
//      18:   | jmp L5
//      20:   #reg0 = #reg3 + #reg2
//      21:   ret #reg0
int main() {
	int a = 0;
	int b = 0;

	while (b >= a) {
		b = (a & 23 & 32 << 2) | 5;
		--a;
	}

	return a + b;
}