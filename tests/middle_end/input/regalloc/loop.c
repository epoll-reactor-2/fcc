//fun main: 4 integer, 4 floating point registers, 0 spills, 0 reloads
//  t0   int   [  2,  20] weight 10   #reg3
//  t1   int   [  2,  20] weight 6    #reg2
//  t2   int   [  2,  19] weight 4    spilled
//  t3   int   [  2,  19] weight 4    spilled
//  t4   int   [  2,  19] weight 4    spilled
//  t5   int   [  2,  19] weight 4    #reg1
//  t6   int   [  2,  19] weight 4    #reg0
//  t7   int   [ 20,  21] weight 2    #reg0
//fun main():
//       0:   int #reg3
//       1:   int #reg2
//       2:   int t2
//       3:   int t3
//       4:   int t4
//       5:   int #reg1
//       6:   int #reg0
//       7:   int #reg0
//       8:   #reg3 = 0
//       9:   #reg2 = 0
//      10:   | #reg4 = #reg2 >= #reg3
//      11:   | if #reg4 != 0 goto L3
//      12:   | jmp L7
//      13:   | #reg1 = #reg3 & 23
//      14:   | #reg0 = 32 << 2
//      15:   | #reg4 = #reg1 & #reg0
//      16:   | #reg5 = #reg4 | 5
//      17:   | #reg2 = #reg5
//      18:   | #reg3 = #reg3 - 1
//      19:   | jmp L2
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