//CompoundStmt <line:0, col:0>
//  StructDecl <line:87, col:1> `node`
//    CompoundStmt <line:87, col:1>
//      VarDecl <line:88, col:5> int `value`
//      VarDecl <line:89, col:5> struct node * `next`
//  FunctionDecl <line:92, col:1>
//    FunctionDeclRetType <line:92, col:1> int
//    FunctionDeclName <line:92, col:1> `main`
//    FunctionDeclArgs <line:92, col:1>
//    FunctionDeclBody <line:92, col:1>
//      CompoundStmt <line:92, col:12>
//        VarDecl <line:93, col:5> int `a`
//          Number <line:93, col:13> 16
//        VarDecl <line:94, col:5> int `b`
//          Number <line:94, col:13> 8
//        VarDecl <line:95, col:5> char `c`
//          CharLiteral <line:95, col:14> '\n'
//        VarDecl <line:96, col:5> float `f`
//          FloatLiteral <line:96, col:15> 0.001000
//        VarDecl <line:97, col:5> char * `s`
//          StringLiteral <line:97, col:15> concat
//        VarDecl <line:98, col:5> struct node `n`
//        VarDecl <line:99, col:5> struct node * `p`
//          Prefix UnaryOperator <line:99, col:22> &
//            Symbol <line:99, col:23> `n`
//        BinaryOperator <line:100, col:7> =
//          Symbol <line:100, col:5> `a`
//          ConditionalOperator <line:100, col:11>
//            Symbol <line:100, col:9> `b`
//            Symbol <line:100, col:13> `a`
//            Symbol <line:100, col:17> `c`
//        BinaryOperator <line:101, col:7> =
//          Symbol <line:101, col:5> `a`
//          BinaryOperator <line:101, col:22> +
//            BinaryOperator <line:101, col:17> -
//              BinaryOperator <line:101, col:12> +
//                Prefix UnaryOperator <line:101, col:9> -
//                  Symbol <line:101, col:10> `b`
//                Symbol <line:101, col:15> `b`
//              Prefix UnaryOperator <line:101, col:19> ~
//                Symbol <line:101, col:20> `b`
//            Prefix UnaryOperator <line:101, col:24> !
//              Symbol <line:101, col:25> `b`
//        BinaryOperator <line:102, col:7> =
//          Symbol <line:102, col:5> `a`
//          BinaryOperator <line:102, col:17> +
//            ImplicitCastExpr <line:102, col:9> -> int
//              Symbol <line:102, col:15> `f`
//            ImplicitCastExpr <line:102, col:19> -> char
//              Symbol <line:102, col:26> `a`
//        Symbol <line:103, col:12> `a`
//        BinaryOperator <line:104, col:20> =
//          StructMember <line:104, col:5>
//            Prefix UnaryOperator <line:104, col:12> *
//              StructMember <line:104, col:5>
//                Prefix UnaryOperator <line:104, col:6> *
//                  Symbol <line:104, col:5> `p`
//                Symbol <line:104, col:8> `next`
//            Symbol <line:104, col:14> `value`
//          StructMember <line:104, col:22>
//            Symbol <line:104, col:22> `n`
//            Symbol <line:104, col:24> `value`
//        BinaryOperator <line:105, col:7> =
//          Symbol <line:105, col:5> `a`
//          BinaryOperator <line:105, col:11> =
//            Symbol <line:105, col:9> `b`
//            Number <line:105, col:13> 1
//        BinaryOperator <line:106, col:7> +=
//          Symbol <line:106, col:5> `a`
//          Symbol <line:106, col:10> `b`
//        BinaryOperator <line:106, col:15> -=
//          Symbol <line:106, col:13> `b`
//          Symbol <line:106, col:18> `a`
//        ReturnStmt <line:107, col:5>
//          ConditionalOperator <line:107, col:18>
//            BinaryOperator <line:107, col:14> <
//              Symbol <line:107, col:12> `a`
//              Symbol <line:107, col:16> `b`
//            Number <line:107, col:20> -1
//            ConditionalOperator <line:107, col:31>
//              BinaryOperator <line:107, col:27> >
//                Symbol <line:107, col:25> `a`
//                Symbol <line:107, col:29> `b`
//              Number <line:107, col:33> 1
//              Number <line:107, col:37> 0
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
