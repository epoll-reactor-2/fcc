//fun main: 4 integer, 4 floating point registers, 1 spills, 1 reloads
//  t0   int   [  2,  15] weight 10   #reg3
//  t1   int   [  2,  15] weight 6    #reg2
//  t2   int   [  2,  14] weight 4    spilled
//  t3   int   [  2,  14] weight 4    #reg1
//  t4   int   [  2,  14] weight 4    #reg0
//fun main():
//       0:   int #reg3
//       1:   int #reg2
//       2:   int t2
//       3:   int #reg1
//       4:   int #reg0
//       5:   #reg3 = 0
//       6:   #reg2 = 0
//       7:   | if #reg2 >= #reg3 goto L2
//       8:   | jmp L15
//       9:   | #reg4 = #reg3 & 23
//            | spill #reg4 -> t2
//      10:   | #reg1 = 32 << 2
//            | reload #reg4 <- t2
//      11:   | #reg0 = #reg4 & #reg1
//      12:   | #reg2 = #reg0 | 5
//      13:   | #reg3 = #reg3 - 1
//      14:   | jmp L7
//      15:   ret #reg3 + #reg2
int main() {
	int a = 0;
	int b = 0;

	while (b >= a) {
		b = (a & 23 & 32 << 2) | 5;
		--a;
	}

	return a + b;
}