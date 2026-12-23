//fun main: 4 integer, 4 floating point registers, 0 spills, 0 reloads
//  t0   int   [  2,  18] weight 10   #reg3
//  t1   int   [  2,  18] weight 6    #reg2
//  t2   int   [  2,  17] weight 4    spilled
//  t3   int   [  2,  17] weight 4    spilled
//  t4   int   [  2,  17] weight 4    #reg1
//  t5   int   [  2,  17] weight 4    #reg0
//  t6   int   [ 18,  19] weight 2    #reg0
//fun main():
//       0:   int #reg3
//       1:   int #reg2
//       2:   int t2
//       3:   int t3
//       4:   int #reg1
//       5:   int #reg0
//       6:   int #reg0
//       7:   #reg3 = 0
//       8:   #reg2 = 0
//       9:   | if #reg2 >= #reg3 goto L2
//      10:   | jmp L6
//      11:   | #reg1 = #reg3 & 23
//      12:   | #reg0 = 32 << 2
//      13:   | #reg4 = #reg1 & #reg0
//      14:   | #reg5 = #reg4 | 5
//      15:   | #reg2 = #reg5
//      16:   | #reg3 = #reg3 - 1
//      17:   | jmp L9
//      18:   #reg0 = #reg3 + #reg2
//      19:   ret #reg0
int main() {
	int a = 0;
	int b = 0;

	while (b >= a) {
		b = (a & 23 & 32 << 2) | 5;
		--a;
	}

	return a + b;
}