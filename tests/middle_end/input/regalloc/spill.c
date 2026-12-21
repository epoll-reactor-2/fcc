//fun main: 4 integer, 4 floating point registers, 7 spills, 9 reloads
//  t0   int   [ 23,  41] weight 3    spilled
//  t1   int   [ 24,  43] weight 3    spilled
//  t2   int   [ 25,  33] weight 2    #reg1
//  t3   int   [ 26,  35] weight 2    spilled
//  t4   int   [ 27,  35] weight 2    #reg3
//  t5   int   [ 28,  37] weight 2    spilled
//  t6   int   [ 29,  39] weight 2    spilled
//  t7   int   [ 30,  39] weight 2    spilled
//  t8   int   [ 31,  40] weight 2    spilled
//  t9   int   [ 32,  41] weight 2    #reg2
//  t10  int   [ 38,  45] weight 2    #reg1
//  t11  int   [ 37,  38] weight 2    #reg0
//  t12  int   [ 36,  37] weight 2    #reg3
//  t13  int   [ 34,  36] weight 2    #reg1
//  t14  int   [ 33,  34] weight 2    #reg0
//  t15  int   [ 35,  36] weight 2    #reg0
//  t16  int   [ 44,  45] weight 2    #reg2
//  t17  int   [ 43,  44] weight 2    #reg0
//  t18  int   [ 42,  43] weight 2    #reg2
//  t19  int   [ 40,  42] weight 2    #reg3
//  t20  int   [ 39,  40] weight 2    #reg0
//  t21  int   [ 41,  42] weight 2    #reg0
//  t22  int   [ 45,  46] weight 2    #reg0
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
//      10:   int #reg1
//      11:   int #reg0
//      12:   int #reg3
//      13:   int #reg1
//      14:   int #reg0
//      15:   int #reg0
//      16:   int #reg2
//      17:   int #reg0
//      18:   int #reg2
//      19:   int #reg3
//      20:   int #reg0
//      21:   int #reg0
//      22:   int #reg0
//      23:   #reg4 = 1
//            spill #reg4 -> t0
//      24:   #reg4 = 2
//            spill #reg4 -> t1
//      25:   #reg1 = 3
//      26:   #reg4 = 4
//            spill #reg4 -> t3
//      27:   #reg3 = 5
//      28:   #reg4 = 6
//            spill #reg4 -> t5
//      29:   #reg4 = 7
//            spill #reg4 -> t6
//      30:   #reg4 = 8
//            spill #reg4 -> t7
//      31:   #reg4 = 9
//            spill #reg4 -> t8
//      32:   #reg2 = 10
//            reload #reg4 <- t1
//      33:   #reg0 = #reg4 * #reg1
//            reload #reg4 <- t0
//      34:   #reg1 = #reg4 + #reg0
//            reload #reg4 <- t3
//      35:   #reg0 = #reg4 / #reg3
//      36:   #reg3 = #reg1 - #reg0
//            reload #reg4 <- t5
//      37:   #reg0 = #reg3 + #reg4
//      38:   #reg1 = #reg0
//            reload #reg4 <- t6
//            reload #reg5 <- t7
//      39:   #reg0 = #reg4 * #reg5
//            reload #reg4 <- t8
//      40:   #reg3 = #reg0 - #reg4
//            reload #reg4 <- t0
//      41:   #reg0 = #reg2 * #reg4
//      42:   #reg2 = #reg3 + #reg0
//            reload #reg4 <- t1
//      43:   #reg0 = #reg2 - #reg4
//      44:   #reg2 = #reg0
//      45:   #reg0 = #reg1 + #reg2
//      46:   ret #reg0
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