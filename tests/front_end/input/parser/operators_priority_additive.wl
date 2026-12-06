//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:14, col:1>
//    FunctionDeclRetType <line:14, col:1> int
//    FunctionDeclName <line:14, col:1> `f`
//    FunctionDeclArgs <line:14, col:1>
//    FunctionDeclBody <line:14, col:1>
//      CompoundStmt <line:14, col:9>
//        ReturnStmt <line:15, col:5>
//          BinaryOperator <line:15, col:14> -
//            Symbol <line:15, col:12> `n`
//            BinaryOperator <line:15, col:18> -
//              Symbol <line:15, col:16> `i`
//              Number <line:15, col:20> 1
int f() {
    return n - i - 1;
}
