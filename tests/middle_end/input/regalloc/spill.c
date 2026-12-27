//fun main: 4 integer, 4 floating point registers, 7 spills, 9 reloads
//  t0   int   [ 20,  37] weight 3    spilled
//  t1   int   [ 21,  39] weight 3    spilled
//  t2   int   [ 22,  30] weight 2    #reg1
//  t3   int   [ 23,  32] weight 2    spilled
//  t4   int   [ 24,  32] weight 2    #reg3
//  t5   int   [ 25,  34] weight 2    spilled
//  t6   int   [ 26,  35] weight 2    spilled
//  t7   int   [ 27,  35] weight 2    spilled
//  t8   int   [ 28,  36] weight 2    spilled
//  t9   int   [ 29,  37] weight 2    #reg2
//  t10  int   [ 34,  40] weight 2    #reg0
//  t11  int   [ 30,  31] weight 2    #reg0
//  t12  int   [ 31,  33] weight 2    #reg1
//  t13  int   [ 32,  33] weight 2    #reg0
//  t14  int   [ 33,  34] weight 2    #reg3
//  t15  int   [ 39,  40] weight 2    #reg1
//  t16  int   [ 35,  36] weight 2    #reg1
//  t17  int   [ 36,  38] weight 2    #reg3
//  t18  int   [ 37,  38] weight 2    #reg1
//  t19  int   [ 38,  39] weight 2    #reg2
//fun main():
//       0:   int t0
//       1:   int t1
//       2:   int #reg1
//       3:   int t3
//       4:   int #reg3
//       5:   int t5
//       6:   int t6
//       7:   int t7
//       8:   int t8
//       9:   int #reg2
//      10:   int #reg0
//      11:   int #reg0
//      12:   int #reg1
//      13:   int #reg0
//      14:   int #reg3
//      15:   int #reg1
//      16:   int #reg1
//      17:   int #reg3
//      18:   int #reg1
//      19:   int #reg2
//      20:   #reg4 = 1
//            spill #reg4 -> t0
//      21:   #reg4 = 2
//            spill #reg4 -> t1
//      22:   #reg1 = 3
//      23:   #reg4 = 4
//            spill #reg4 -> t3
//      24:   #reg3 = 5
//      25:   #reg4 = 6
//            spill #reg4 -> t5
//      26:   #reg4 = 7
//            spill #reg4 -> t6
//      27:   #reg4 = 8
//            spill #reg4 -> t7
//      28:   #reg4 = 9
//            spill #reg4 -> t8
//      29:   #reg2 = 10
//            reload #reg4 <- t1
//      30:   #reg0 = #reg4 * #reg1
//            reload #reg4 <- t0
//      31:   #reg1 = #reg4 + #reg0
//            reload #reg4 <- t3
//      32:   #reg0 = #reg4 / #reg3
//      33:   #reg3 = #reg1 - #reg0
//            reload #reg4 <- t5
//      34:   #reg0 = #reg3 + #reg4
//            reload #reg4 <- t6
//            reload #reg5 <- t7
//      35:   #reg1 = #reg4 * #reg5
//            reload #reg4 <- t8
//      36:   #reg3 = #reg1 - #reg4
//            reload #reg4 <- t0
//      37:   #reg1 = #reg2 * #reg4
//      38:   #reg2 = #reg3 + #reg1
//            reload #reg4 <- t1
//      39:   #reg1 = #reg2 - #reg4
//      40:   ret #reg0 + #reg1
int main() {
    int a = 1;
    int b = 2;
    int c = 3;
    int d = 4;
    int e = 5;
    int f = 6;
    int g = 7;
    int h = 8;
    int i = 9;
    int j = 10;

    // Perform a complex series of operations to ensure spill
    int result1 = a + b * c - d / e + f;
    int result2 = g * h - i + j * a - b;

    return result1 + result2;
}