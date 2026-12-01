//fun main: 4 integer, 4 floating point registers, 7 spills, 9 reloads
//  t0   int   [ 23,  40] weight 3    spilled
//  t1   int   [ 24,  41] weight 3    spilled
//  t2   int   [ 25,  33] weight 2    #reg0
//  t3   int   [ 26,  34] weight 2    spilled
//  t4   int   [ 27,  34] weight 2    #reg3
//  t5   int   [ 28,  35] weight 2    #reg2
//  t6   int   [ 29,  39] weight 2    spilled
//  t7   int   [ 30,  39] weight 2    spilled
//  t8   int   [ 31,  42] weight 2    spilled
//  t9   int   [ 32,  40] weight 2    spilled
//  t10  int   [ 38,  45] weight 2    #reg0
//  t11  int   [ 37,  38] weight 2    #reg1
//  t12  int   [ 36,  37] weight 2    #reg0
//  t13  int   [ 33,  36] weight 2    #reg1
//  t14  int   [ 35,  36] weight 2    #reg3
//  t15  int   [ 34,  35] weight 2    #reg0
//  t16  int   [ 44,  45] weight 2    #reg2
//  t17  int   [ 43,  44] weight 2    #reg3
//  t18  int   [ 39,  43] weight 2    #reg1
//  t19  int   [ 42,  43] weight 2    #reg2
//  t20  int   [ 41,  42] weight 2    #reg3
//  t21  int   [ 40,  41] weight 2    #reg2
//  t22  int   [ 45,  46] weight 2    #reg1
//fun main():
//       0:   int t0
//       4:   int #reg0
//       6:   int t3
//       8:   int #reg3
//      10:   int #reg2
//      12:   int t6
//      14:   int t7
//      16:   int t8
//      18:   int t9
//      20:   int #reg0
//      21:   int #reg1
//      22:   int #reg0
//      23:   int #reg1
//      25:   int #reg3
//      26:   int #reg0
//      32:   int #reg2
//      33:   int #reg3
//      34:   int #reg1
//      36:   int #reg2
//      37:   int #reg3
//      38:   int #reg2
//      44:   int #reg1
//       2:   int t1
//       1:   #reg4 = 1
//            spill #reg4 -> t0
//       3:   #reg4 = 2
//            spill #reg4 -> t1
//       5:   #reg0 = 3
//       7:   #reg4 = 4
//            spill #reg4 -> t3
//       9:   #reg3 = 5
//      11:   #reg2 = 6
//      13:   #reg4 = 7
//            spill #reg4 -> t6
//      15:   #reg4 = 8
//            spill #reg4 -> t7
//      17:   #reg4 = 9
//            spill #reg4 -> t8
//      19:   #reg4 = 10
//            spill #reg4 -> t9
//            reload #reg4 <- t1
//      24:   #reg1 = #reg4 * #reg0
//            reload #reg4 <- t3
//      27:   #reg0 = #reg4 / #reg3
//      28:   #reg3 = #reg0 + #reg2
//      29:   #reg0 = #reg1 - #reg3
//            reload #reg4 <- t0
//      30:   #reg1 = #reg4 + #reg0
//      31:   #reg0 = #reg1
//            reload #reg4 <- t6
//            reload #reg5 <- t7
//      35:   #reg1 = #reg4 * #reg5
//            reload #reg4 <- t9
//            reload #reg5 <- t0
//      39:   #reg2 = #reg4 * #reg5
//            reload #reg4 <- t1
//      40:   #reg3 = #reg2 - #reg4
//            reload #reg4 <- t8
//      41:   #reg2 = #reg4 + #reg3
//      42:   #reg3 = #reg1 - #reg2
//      43:   #reg2 = #reg3
//      45:   #reg1 = #reg0 + #reg2
//      46:   ret #reg1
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