//CompoundStmt <line:0, col:0>
//  StructDecl <line:90, col:1> `node`
//    CompoundStmt <line:90, col:1>
//      VarDecl <line:91, col:5> int `value`
//      VarDecl <line:92, col:5> struct node * `next`
//  FunctionDecl <line:95, col:1>
//    FunctionDeclRetType <line:95, col:1> int
//    FunctionDeclName <line:95, col:1> `main`
//    FunctionDeclArgs <line:95, col:1>
//    FunctionDeclBody <line:95, col:1>
//      CompoundStmt <line:95, col:12>
//        VarDecl <line:96, col:5> int `a`
//          Number <line:96, col:13> 16
//        VarDecl <line:97, col:5> int `b`
//          Number <line:97, col:13> 8
//        VarDecl <line:98, col:5> char `c`
//          CharLiteral <line:98, col:14> '\n'
//        VarDecl <line:99, col:5> float `f`
//          ImplicitCastExpr <line:99, col:11> -> float
//            FloatLiteral <line:99, col:15> 0.001000
//        VarDecl <line:100, col:5> char * `s`
//          StringLiteral <line:100, col:15> concat
//        ArrayDecl <line:101, col:5> char [16] `n`
//        VarDecl <line:102, col:5> struct node * `p`
//          ImplicitCastExpr <line:102, col:22> -> struct node *
//            Symbol <line:102, col:23> `n`
//        BinaryOperator <line:103, col:7> =
//          Symbol <line:103, col:5> `a`
//          ConditionalOperator <line:103, col:11>
//            Symbol <line:103, col:9> `b`
//            Symbol <line:103, col:13> `a`
//            ImplicitCastExpr <line:103, col:11> -> int
//              Symbol <line:103, col:17> `c`
//        BinaryOperator <line:104, col:7> =
//          Symbol <line:104, col:5> `a`
//          BinaryOperator <line:104, col:22> +
//            BinaryOperator <line:104, col:17> -
//              BinaryOperator <line:104, col:12> +
//                Prefix UnaryOperator <line:104, col:9> -
//                  Symbol <line:104, col:10> `b`
//                Symbol <line:104, col:15> `b`
//              Prefix UnaryOperator <line:104, col:19> ~
//                Symbol <line:104, col:20> `b`
//            Prefix UnaryOperator <line:104, col:24> !
//              Symbol <line:104, col:25> `b`
//        BinaryOperator <line:105, col:7> =
//          Symbol <line:105, col:5> `a`
//          BinaryOperator <line:105, col:17> +
//            ImplicitCastExpr <line:105, col:9> -> int
//              Symbol <line:105, col:15> `f`
//            ImplicitCastExpr <line:105, col:19> -> char
//              Symbol <line:105, col:26> `a`
//        Symbol <line:106, col:12> `a`
//        BinaryOperator <line:107, col:20> =
//          Prefix UnaryOperator <line:107, col:14> *
//            ImplicitCastExpr <line:107, col:12> -> int *
//              Prefix UnaryOperator <line:107, col:8> *
//                ImplicitCastExpr <line:107, col:8> -> struct node **
//                  BinaryOperator <line:107, col:8> +
//                    ImplicitCastExpr <line:107, col:6> -> char *
//                      Symbol <line:107, col:5> `p`
//                    Number <line:107, col:8> 8
//          Prefix UnaryOperator <line:107, col:24> *
//            ImplicitCastExpr <line:107, col:23> -> int *
//              Symbol <line:107, col:22> `n`
//        BinaryOperator <line:108, col:7> =
//          Symbol <line:108, col:5> `a`
//          BinaryOperator <line:108, col:11> =
//            Symbol <line:108, col:9> `b`
//            Number <line:108, col:13> 1
//        BinaryOperator <line:109, col:7> +=
//          Symbol <line:109, col:5> `a`
//          Symbol <line:109, col:10> `b`
//        BinaryOperator <line:109, col:15> -=
//          Symbol <line:109, col:13> `b`
//          Symbol <line:109, col:18> `a`
//        ReturnStmt <line:110, col:5>
//          ConditionalOperator <line:110, col:18>
//            BinaryOperator <line:110, col:14> <
//              Symbol <line:110, col:12> `a`
//              Symbol <line:110, col:16> `b`
//            Number <line:110, col:20> -1
//            ConditionalOperator <line:110, col:31>
//              BinaryOperator <line:110, col:27> >
//                Symbol <line:110, col:25> `a`
//                Symbol <line:110, col:29> `b`
//              Number <line:110, col:33> 1
//              Number <line:110, col:37> 0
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
