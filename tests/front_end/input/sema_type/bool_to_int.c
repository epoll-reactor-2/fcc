//CompoundStmt
//  FunctionDecl
//    FunctionDeclRetType boolean
//    FunctionDeclName `g`
//    FunctionDeclArgs
//    FunctionDeclBody
//      CompoundStmt
//        ReturnStmt
//          ImplicitCastExpr -> boolean
//            Number 1
_Bool g() {
    return 1;
}
