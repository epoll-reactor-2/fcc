//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:46, col:1>
//    FunctionDeclRetType <line:46, col:1> int
//    FunctionDeclName <line:46, col:1> `f`
//    FunctionDeclArgs <line:46, col:1>
//      CompoundStmt <line:46, col:12>
//        VarDecl <line:46, col:7> int `n`
//    FunctionDeclBody <line:46, col:1>
//      CompoundStmt <line:46, col:14>
//        VarDecl <line:47, col:5> int `s`
//          Number <line:47, col:13> 0
//        VarDecl <line:48, col:5> int `x`
//          Number <line:48, col:13> 1
//        ForStmt <line:50, col:5>
//          ForStmtInit <line:50, col:10>
//            VarDecl <line:50, col:10> int `i`
//              Number <line:50, col:18> 0
//          ForStmtCondition <line:50, col:23>
//            BinaryOperator <line:50, col:23> <
//              Symbol <line:50, col:21> `i`
//              Symbol <line:50, col:25> `n`
//          ForStmtIncrement <line:50, col:28>
//            Prefix UnaryOperator <line:50, col:28> ++
//              Symbol <line:50, col:30> `i`
//          ForStmtBody <line:50, col:33>
//            CompoundStmt <line:50, col:33>
//              BinaryOperator <line:51, col:11> +=
//                Symbol <line:51, col:9> `s`
//                Symbol <line:51, col:14> `x`
//              BinaryOperator <line:52, col:11> *=
//                Symbol <line:52, col:9> `x`
//                Number <line:52, col:14> 2
//        ReturnStmt <line:55, col:5>
//          Symbol <line:55, col:12> `s`
//    FunctionDecl <line:58, col:1>
//      FunctionDeclRetType <line:58, col:1> int
//      FunctionDeclName <line:58, col:1> `main`
//      FunctionDeclArgs <line:58, col:1>
//      FunctionDeclBody <line:58, col:1>
//        CompoundStmt <line:58, col:12>
//          ReturnStmt <line:59, col:5>
//            FunctionCall <line:59, col:12> `f`
//              FunctionCallArgs <line:59, col:12>
//                CompoundStmt <line:59, col:12>
//                  Number <line:59, col:14> 1000
int f(int n) {
    int s = 0;
    int x = 1;

    for (int i = 0; i < n; ++i) {
        s += x;
        x *= 2;
    }

    return s;
}

int main() {
    return f(1000);
}