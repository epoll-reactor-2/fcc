//CompoundStmt <line:0, col:0>
//  StructDecl <line:89, col:1> `node`
//    CompoundStmt <line:89, col:1>
//      VarDecl <line:90, col:5> int `value`
//      VarDecl <line:91, col:5> struct node * `next`
//  FunctionDecl <line:94, col:1>
//    FunctionDeclRetType <line:94, col:1> int
//    FunctionDeclName <line:94, col:1> `main`
//    FunctionDeclArgs <line:94, col:1>
//    FunctionDeclBody <line:94, col:1>
//      CompoundStmt <line:94, col:12>
//        VarDecl <line:95, col:5> int `a`
//          Number <line:95, col:13> 16
//        VarDecl <line:96, col:5> int `b`
//          Number <line:96, col:13> 8
//        VarDecl <line:97, col:5> char `c`
//          CharLiteral <line:97, col:14> '\n'
//        VarDecl <line:98, col:5> float `f`
//          FloatLiteral <line:98, col:15> 0.001000
//        VarDecl <line:99, col:5> char * `s`
//          StringLiteral <line:99, col:15> concat
//        ArrayDecl <line:100, col:5> char [16] `n`
//        VarDecl <line:101, col:5> struct node * `p`
//          ImplicitCastExpr <line:101, col:22> -> struct node *
//            Symbol <line:101, col:23> `n`
//        BinaryOperator <line:102, col:7> =
//          Symbol <line:102, col:5> `a`
//          ConditionalOperator <line:102, col:11>
//            Symbol <line:102, col:9> `b`
//            Symbol <line:102, col:13> `a`
//            ImplicitCastExpr <line:102, col:11> -> int
//              Symbol <line:102, col:17> `c`
//        BinaryOperator <line:103, col:7> =
//          Symbol <line:103, col:5> `a`
//          BinaryOperator <line:103, col:22> +
//            BinaryOperator <line:103, col:17> -
//              BinaryOperator <line:103, col:12> +
//                Prefix UnaryOperator <line:103, col:9> -
//                  Symbol <line:103, col:10> `b`
//                Symbol <line:103, col:15> `b`
//              Prefix UnaryOperator <line:103, col:19> ~
//                Symbol <line:103, col:20> `b`
//            Prefix UnaryOperator <line:103, col:24> !
//              Symbol <line:103, col:25> `b`
//        BinaryOperator <line:104, col:7> =
//          Symbol <line:104, col:5> `a`
//          BinaryOperator <line:104, col:17> +
//            ImplicitCastExpr <line:104, col:9> -> int
//              Symbol <line:104, col:15> `f`
//            ImplicitCastExpr <line:104, col:19> -> char
//              Symbol <line:104, col:26> `a`
//        Symbol <line:105, col:12> `a`
//        BinaryOperator <line:106, col:20> =
//          Prefix UnaryOperator <line:106, col:14> *
//            ImplicitCastExpr <line:106, col:12> -> int *
//              Prefix UnaryOperator <line:106, col:8> *
//                ImplicitCastExpr <line:106, col:8> -> struct node **
//                  BinaryOperator <line:106, col:8> +
//                    ImplicitCastExpr <line:106, col:6> -> char *
//                      Symbol <line:106, col:5> `p`
//                    Number <line:106, col:8> 8
//          Prefix UnaryOperator <line:106, col:24> *
//            ImplicitCastExpr <line:106, col:23> -> int *
//              Symbol <line:106, col:22> `n`
//        BinaryOperator <line:107, col:7> =
//          Symbol <line:107, col:5> `a`
//          BinaryOperator <line:107, col:11> =
//            Symbol <line:107, col:9> `b`
//            Number <line:107, col:13> 1
//        BinaryOperator <line:108, col:7> +=
//          Symbol <line:108, col:5> `a`
//          Symbol <line:108, col:10> `b`
//        BinaryOperator <line:108, col:15> -=
//          Symbol <line:108, col:13> `b`
//          Symbol <line:108, col:18> `a`
//        ReturnStmt <line:109, col:5>
//          ConditionalOperator <line:109, col:18>
//            BinaryOperator <line:109, col:14> <
//              Symbol <line:109, col:12> `a`
//              Symbol <line:109, col:16> `b`
//            Number <line:109, col:20> -1
//            ConditionalOperator <line:109, col:31>
//              BinaryOperator <line:109, col:27> >
//                Symbol <line:109, col:25> `a`
//                Symbol <line:109, col:29> `b`
//              Number <line:109, col:33> 1
//              Number <line:109, col:37> 0
/* Operators of C. */
struct node {
    int value;
    struct node *next;
};

int main() {
    int a = 0x10;
    int b = 010;
    char c = '\n';
    float f = 1e-3;
    char *s = "con" "cat";
    struct node n;
    struct node *p = &n;
    a = b ? a : c;
    a = -b + +b - ~b + !b;
    a = (int) f + (char) a;
    (void) a;
    p->next->value = n.value;
    a = b = 1;
    a += b, b -= a;
    return a < b ? -1 : a > b ? 1 : 0;
}
