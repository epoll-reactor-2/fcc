//CompoundStmt <line:0, col:0>
//  StructDecl <line:121, col:9> `point`
//    CompoundStmt <line:121, col:9>
//      VarDecl <line:122, col:5> int `x`
//      VarDecl <line:123, col:5> int `y`
//  StructDecl <line:126, col:9> `complex_t`
//    CompoundStmt <line:126, col:9>
//      VarDecl <line:127, col:5> float `re`
//      VarDecl <line:128, col:5> float `im`
//  FunctionProtoDecl <line:133, col:1>
//    FunctionProtoRetType <line:133, col:1> static int
//    FunctionProtoName <line:133, col:1> `f`
//    FunctionProtoArgs <line:133, col:1>
//  FunctionProtoDecl <line:134, col:1>
//    FunctionProtoRetType <line:134, col:1> int
//    FunctionProtoName <line:134, col:1> `g`
//    FunctionProtoArgs <line:134, col:1>
//      CompoundStmt <line:134, col:25>
//        VarDecl <line:134, col:14> int ``
//        VarDecl <line:134, col:19> char * ``
//  FunctionDecl <line:136, col:1>
//    FunctionDeclRetType <line:136, col:1> static int
//    FunctionDeclName <line:136, col:1> `f`
//    FunctionDeclArgs <line:136, col:1>
//    FunctionDeclBody <line:136, col:1>
//      CompoundStmt <line:136, col:13>
//        VarDecl <line:137, col:5> int `a`
//          Number <line:137, col:19> 1
//        VarDecl <line:137, col:5> int * `b`
//          Prefix UnaryOperator <line:137, col:29> &
//            Symbol <line:137, col:30> `a`
//        ArrayDecl <line:137, col:5> int [2][3] `c`
//        VarDecl <line:138, col:5> long `ll`
//          Number <line:138, col:20> 1
//        VarDecl <line:139, col:5> char `sc`
//          CharLiteral <line:139, col:22> 'c'
//        VarDecl <line:140, col:5> double `d`
//          FloatLiteral <line:140, col:16> 2.500000
//        VarDecl <line:141, col:5> boolean `flag`
//          BooleanLiteral <line:141, col:18> true
//        ArrayDecl <line:142, col:5> char [8] `p`
//        VarDecl <line:143, col:5> struct point * `pp`
//          ImplicitCastExpr <line:143, col:19> -> struct point *
//            Symbol <line:143, col:20> `p`
//        ArrayDecl <line:144, col:5> char [8] `z`
//        ArrayDecl <line:145, col:5> int [3] `arr`
//        BinaryOperator <line:145, col:19> =
//          ArrayAccess <line:145, col:19> `arr`
//            Number <line:145, col:19> 0
//          Number <line:145, col:19> 1
//        BinaryOperator <line:145, col:22> =
//          ArrayAccess <line:145, col:22> `arr`
//            Number <line:145, col:22> 1
//          Number <line:145, col:22> -2
//        BinaryOperator <line:145, col:26> =
//          ArrayAccess <line:145, col:26> `arr`
//            Number <line:145, col:26> 2
//          Number <line:145, col:26> 11
//        ArrayDecl <line:146, col:5> int [2][2] `matrix`
//        BinaryOperator <line:146, col:28> =
//          Prefix UnaryOperator <line:146, col:28> *
//            ImplicitCastExpr <line:146, col:28> -> int *
//              BinaryOperator <line:146, col:28> +
//                ImplicitCastExpr <line:146, col:28> -> char *
//                  Symbol <line:146, col:28> `matrix`
//                Number <line:146, col:28> 0
//          Number <line:146, col:28> 1
//        BinaryOperator <line:146, col:35> =
//          Prefix UnaryOperator <line:146, col:35> *
//            ImplicitCastExpr <line:146, col:35> -> int *
//              BinaryOperator <line:146, col:35> +
//                ImplicitCastExpr <line:146, col:35> -> char *
//                  Symbol <line:146, col:35> `matrix`
//                Number <line:146, col:35> 8
//          Number <line:146, col:35> 3
//        BinaryOperator <line:146, col:38> =
//          Prefix UnaryOperator <line:146, col:38> *
//            ImplicitCastExpr <line:146, col:38> -> int *
//              BinaryOperator <line:146, col:38> +
//                ImplicitCastExpr <line:146, col:38> -> char *
//                  Symbol <line:146, col:38> `matrix`
//                Number <line:146, col:38> 12
//          Number <line:146, col:38> 4
//        BinaryOperator <line:146, col:5> =
//          Prefix UnaryOperator <line:146, col:5> *
//            ImplicitCastExpr <line:146, col:5> -> int *
//              BinaryOperator <line:146, col:5> +
//                ImplicitCastExpr <line:146, col:5> -> char *
//                  Symbol <line:146, col:5> `matrix`
//                Number <line:146, col:5> 4
//          Number <line:146, col:5> 0
//        ArrayDecl <line:147, col:5> char [4] `s`
//        BinaryOperator <line:147, col:17> =
//          ArrayAccess <line:147, col:17> `s`
//            Number <line:147, col:17> 0
//          CharLiteral <line:147, col:17> 'a'
//        BinaryOperator <line:147, col:17> =
//          ArrayAccess <line:147, col:17> `s`
//            Number <line:147, col:17> 1
//          CharLiteral <line:147, col:17> 'b'
//        BinaryOperator <line:147, col:17> =
//          ArrayAccess <line:147, col:17> `s`
//            Number <line:147, col:17> 2
//          CharLiteral <line:147, col:17> 'c'
//        BinaryOperator <line:147, col:17> =
//          ArrayAccess <line:147, col:17> `s`
//            Number <line:147, col:17> 3
//          CharLiteral <line:147, col:17> '\0'
//        VarDecl <line:148, col:5> int `sizes`
//          BinaryOperator <line:148, col:62> +
//            BinaryOperator <line:148, col:42> +
//              BinaryOperator <line:148, col:29> +
//                Number <line:148, col:17> 4
//                Number <line:148, col:31> 12
//              Number <line:148, col:44> 8
//            Number <line:148, col:64> 8
//        ReturnStmt <line:149, col:5>
//          Number <line:149, col:12> 10
/* Declaration specifiers, declarators,
   typedef, enum and initializers. */
typedef struct point {
    int x;
    int y;
} point_t;

typedef struct {
    float re;
    float im;
} complex_t;

enum { ZERO, ONE, TEN = 10, ELEVEN };

static int f(void);
extern int g(int, char *);

int f(void) {
    const int a = ONE, *b = &a, c[2][3];
    long long ll = 1;
    signed char sc = 'c';
    double d = 2.5;
    _Bool flag = true;
    point_t p;
    point_t *pp = &p;
    complex_t z;
    int arr[] = { 1, -2, ELEVEN };
    int matrix[2][2] = { { 1 }, { 3, 4 } };
    char s[4] = "abc";
    int sizes = sizeof(int) + sizeof arr + sizeof(point_t *) + _Alignof(double);
    return TEN;
}
