//fun main: 4 integer, 4 floating point registers, 1 spills, 2 reloads
//  t0   int   [ 10,  17] weight 4    #reg3
//  t1   int   [ 11,  17] weight 3    spilled
//  t2   int   [ 13,  13] weight 1    #reg1
//  t3   int   [ 12,  13] weight 2    #reg0
//  t4   int   [ 14,  14] weight 1    #reg0
//  t5   int   [ 15,  18] weight 2    #reg2
//  t6   int   [ 16,  19] weight 2    #reg1
//  t7   int   [ 19,  20] weight 2    #reg0
//  t8   int   [ 18,  19] weight 2    #reg3
//  t9   int   [ 17,  18] weight 2    #reg0
//fun main():
//       0:   int #reg3
//       1:   int t1
//       2:   int #reg1
//       3:   int #reg0
//       4:   int #reg0
//       5:   int #reg2
//       6:   int #reg1
//       7:   int #reg0
//       8:   int #reg3
//       9:   int #reg0
//      10:   #reg3 = 0
//      11:   #reg4 = 1
//            spill #reg4 -> t1
//            reload #reg4 <- t1
//      12:   #reg0 = #reg3 + #reg4
//      13:   #reg1 = #reg0
//      14:   #reg0 = #reg3
//      15:   #reg2 = 9
//      16:   #reg1 = 8
//            reload #reg4 <- t1
//      17:   #reg0 = #reg3 + #reg4
//      18:   #reg3 = #reg2 + #reg0
//      19:   #reg0 = #reg1 + #reg3
//      20:   ret #reg0
int main() {
	int a = 0;
	int b = 1;
	int c = a + b;
	int d = a;
	int e = 9;
	int f = 8;
	return f + e + a + b;
}