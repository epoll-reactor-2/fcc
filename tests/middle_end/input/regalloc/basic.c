//fun main: 4 integer, 4 floating point registers, 1 spills, 2 reloads
//  t0   int   [  8,  15] weight 4    #reg3
//  t1   int   [  9,  16] weight 3    spilled
//  t2   int   [ 10,  10] weight 1    #reg0
//  t3   int   [ 11,  11] weight 1    #reg0
//  t4   int   [ 12,  14] weight 2    #reg2
//  t5   int   [ 13,  14] weight 2    #reg1
//  t6   int   [ 14,  15] weight 2    #reg0
//  t7   int   [ 15,  16] weight 2    #reg1
//fun main():
//       0:   int #reg3
//       1:   int t1
//       2:   int #reg0
//       3:   int #reg0
//       4:   int #reg2
//       5:   int #reg1
//       6:   int #reg0
//       7:   int #reg1
//       8:   #reg3 = 0
//       9:   #reg4 = 1
//            spill #reg4 -> t1
//            reload #reg4 <- t1
//      10:   #reg0 = #reg3 + #reg4
//      11:   #reg0 = #reg3
//      12:   #reg2 = 9
//      13:   #reg1 = 8
//      14:   #reg0 = #reg1 + #reg2
//      15:   #reg1 = #reg0 + #reg3
//            reload #reg4 <- t1
//      16:   ret #reg1 + #reg4
int main() {
	int a = 0;
	int b = 1;
	int c = a + b;
	int d = a;
	int e = 9;
	int f = 8;
	return f + e + a + b;
}