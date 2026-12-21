//CompoundStmt <line:0, col:0>
//  StructDecl <line:34, col:1> `custom`
//    CompoundStmt <line:34, col:1>
//      VarDecl <line:35, col:5> int `a`
//      VarDecl <line:36, col:5> int `b`
//      VarDecl <line:37, col:5> int `c`
//      StructDecl <line:38, col:5> `nested`
//        CompoundStmt <line:38, col:5>
//          VarDecl <line:39, col:9> int `d`
//          VarDecl <line:40, col:9> int `e`
//          StructDecl <line:41, col:9> `nested_too_much`
//            CompoundStmt <line:41, col:9>
//              VarDecl <line:42, col:13> int `f`
//              VarDecl <line:43, col:13> int `g`
//              VarDecl <line:44, col:13> int `h`
//          VarDecl <line:41, col:9> struct nested_too_much `nested_too_much`
//      VarDecl <line:38, col:5> struct nested `nested`
//  FunctionDecl <line:49, col:1>
//    FunctionDeclRetType <line:49, col:1> void
//    FunctionDeclName <line:49, col:1> `f`
//    FunctionDeclArgs <line:49, col:1>
//    FunctionDeclBody <line:49, col:1>
//      CompoundStmt <line:49, col:10>
//        VarDecl <line:50, col:5> struct custom `x`
//        BinaryOperator <line:51, col:32> =
//          StructMember <line:51, col:5>
//            Symbol <line:51, col:5> `x`
//            StructMember <line:51, col:7>
//              Symbol <line:51, col:7> `nested`
//              StructMember <line:51, col:14>
//                Symbol <line:51, col:14> `nested_too_much`
//                Symbol <line:51, col:30> `f`
//          Number <line:51, col:34> 1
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
