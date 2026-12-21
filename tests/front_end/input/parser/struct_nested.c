//CompoundStmt <line:0, col:0>
//  StructDecl <line:36, col:1> `custom`
//    CompoundStmt <line:36, col:1>
//      VarDecl <line:37, col:5> int `a`
//      VarDecl <line:38, col:5> int `b`
//      VarDecl <line:39, col:5> int `c`
//      StructDecl <line:40, col:5> `nested`
//        CompoundStmt <line:40, col:5>
//          VarDecl <line:41, col:9> int `d`
//          VarDecl <line:42, col:9> int `e`
//          StructDecl <line:43, col:9> `nested_too_much`
//            CompoundStmt <line:43, col:9>
//              VarDecl <line:44, col:13> int `f`
//              VarDecl <line:45, col:13> int `g`
//              VarDecl <line:46, col:13> int `h`
//          ArrayDecl <line:43, col:9> char [12] `nested_too_much`
//      ArrayDecl <line:40, col:5> char [20] `nested`
//  FunctionDecl <line:51, col:1>
//    FunctionDeclRetType <line:51, col:1> void
//    FunctionDeclName <line:51, col:1> `f`
//    FunctionDeclArgs <line:51, col:1>
//    FunctionDeclBody <line:51, col:1>
//      CompoundStmt <line:51, col:10>
//        ArrayDecl <line:52, col:5> char [32] `x`
//        BinaryOperator <line:53, col:32> =
//          Prefix UnaryOperator <line:53, col:30> *
//            ImplicitCastExpr <line:53, col:14> -> int *
//              BinaryOperator <line:53, col:14> +
//                ImplicitCastExpr <line:53, col:7> -> char *
//                  BinaryOperator <line:53, col:7> +
//                    ImplicitCastExpr <line:53, col:6> -> char *
//                      Symbol <line:53, col:5> `x`
//                    Number <line:53, col:7> 12
//                Number <line:53, col:14> 8
//          Number <line:53, col:34> 1
struct custom {
    int a;
    int b;
    int c;
    struct nested {
        int d;
        int e;
        struct nested_too_much {
            int f;
            int g;
            int h;
        } nested_too_much;
    } nested;
};

void f() {
    struct custom x;
    x.nested.nested_too_much.f = 1;
}
