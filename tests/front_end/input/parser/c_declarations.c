//CompoundStmt <line:0, col:0>
//  StructDecl <line:109, col:9> `point`
//    CompoundStmt <line:109, col:9>
//      VarDecl <line:110, col:5> int `x`
//      VarDecl <line:111, col:5> int `y`
//  StructDecl <line:114, col:9> `complex_t`
//    CompoundStmt <line:114, col:9>
//      VarDecl <line:115, col:5> float `re`
//      VarDecl <line:116, col:5> float `im`
//  FunctionProtoDecl <line:121, col:1>
//    FunctionProtoRetType <line:121, col:1> static int
//    FunctionProtoName <line:121, col:1> `f`
//    FunctionProtoArgs <line:121, col:1>
//  FunctionProtoDecl <line:122, col:1>
//    FunctionProtoRetType <line:122, col:1> int
//    FunctionProtoName <line:122, col:1> `g`
//    FunctionProtoArgs <line:122, col:1>
//      CompoundStmt <line:122, col:25>
//        VarDecl <line:122, col:14> int ``
//        VarDecl <line:122, col:19> char * ``
//  FunctionDecl <line:124, col:1>
//    FunctionDeclRetType <line:124, col:1> static int
//    FunctionDeclName <line:124, col:1> `f`
//    FunctionDeclArgs <line:124, col:1>
//    FunctionDeclBody <line:124, col:1>
//      CompoundStmt <line:124, col:13>
//        VarDecl <line:125, col:5> int `a`
//          Number <line:125, col:19> 1
//        VarDecl <line:125, col:5> int * `b`
//          Prefix UnaryOperator <line:125, col:29> &
//            Symbol <line:125, col:30> `a`
//        ArrayDecl <line:125, col:5> int [2][3] `c`
//        VarDecl <line:126, col:5> long `ll`
//          Number <line:126, col:20> 1
//        VarDecl <line:127, col:5> char `sc`
//          CharLiteral <line:127, col:22> 'c'
//        VarDecl <line:128, col:5> float `d`
//          FloatLiteral <line:128, col:16> 2.500000
//        VarDecl <line:129, col:5> boolean `flag`
//          BooleanLiteral <line:129, col:18> true
//        VarDecl <line:130, col:5> struct point `p`
//        VarDecl <line:131, col:5> struct point * `pp`
//          Prefix UnaryOperator <line:131, col:19> &
//            Symbol <line:131, col:20> `p`
//        VarDecl <line:132, col:5> struct complex_t `z`
//        ArrayDecl <line:133, col:5> int [3] `arr`
//        BinaryOperator <line:133, col:19> =
//          ArrayAccess <line:133, col:19> `arr`
//            Number <line:133, col:19> 0
//          Number <line:133, col:19> 1
//        BinaryOperator <line:133, col:22> =
//          ArrayAccess <line:133, col:22> `arr`
//            Number <line:133, col:22> 1
//          Number <line:133, col:22> -2
//        BinaryOperator <line:133, col:26> =
//          ArrayAccess <line:133, col:26> `arr`
//            Number <line:133, col:26> 2
//          Number <line:133, col:26> 11
//        ArrayDecl <line:134, col:5> int [2][2] `matrix`
//        BinaryOperator <line:134, col:28> =
//          ArrayAccess <line:134, col:28> `matrix`
//            Number <line:134, col:28> 0
//            Number <line:134, col:28> 0
//          Number <line:134, col:28> 1
//        BinaryOperator <line:134, col:35> =
//          ArrayAccess <line:134, col:35> `matrix`
//            Number <line:134, col:35> 1
//            Number <line:134, col:35> 0
//          Number <line:134, col:35> 3
//        BinaryOperator <line:134, col:38> =
//          ArrayAccess <line:134, col:38> `matrix`
//            Number <line:134, col:38> 1
//            Number <line:134, col:38> 1
//          Number <line:134, col:38> 4
//        BinaryOperator <line:134, col:5> =
//          ArrayAccess <line:134, col:5> `matrix`
//            Number <line:134, col:5> 0
//            Number <line:134, col:5> 1
//          Number <line:134, col:5> 0
//        ArrayDecl <line:135, col:5> char [4] `s`
//        BinaryOperator <line:135, col:17> =
//          ArrayAccess <line:135, col:17> `s`
//            Number <line:135, col:17> 0
//          CharLiteral <line:135, col:17> 'a'
//        BinaryOperator <line:135, col:17> =
//          ArrayAccess <line:135, col:17> `s`
//            Number <line:135, col:17> 1
//          CharLiteral <line:135, col:17> 'b'
//        BinaryOperator <line:135, col:17> =
//          ArrayAccess <line:135, col:17> `s`
//            Number <line:135, col:17> 2
//          CharLiteral <line:135, col:17> 'c'
//        BinaryOperator <line:135, col:17> =
//          ArrayAccess <line:135, col:17> `s`
//            Number <line:135, col:17> 3
//          CharLiteral <line:135, col:17> '\0'
//        VarDecl <line:136, col:5> int `sizes`
//          BinaryOperator <line:136, col:62> +
//            BinaryOperator <line:136, col:42> +
//              BinaryOperator <line:136, col:29> +
//                Number <line:136, col:17> 4
//                Number <line:136, col:31> 12
//              Number <line:136, col:44> 8
//            Number <line:136, col:64> 4
//        ReturnStmt <line:137, col:5>
//          Number <line:137, col:12> 10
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
