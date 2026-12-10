//CompoundStmt
//  FunctionDecl
//    FunctionDeclRetType int
//    FunctionDeclName `main`
//    FunctionDeclArgs
//    FunctionDeclBody
//      CompoundStmt
//        VarDecl char * `s`
//          StringLiteral ab
//        VarDecl int `n`
//          ImplicitCastExpr -> int
//            ArrayAccess `s`
//              Number 0
//        VarDecl char `c`
//          ImplicitCastExpr -> char
//            Symbol `n`
//        WhileStmt
//          WhileStmtCond
//            BinaryOperator !=
//              ArrayAccess `s`
//                Symbol `n`
//              Symbol `c`
//          WhileStmtBody
//            CompoundStmt
//        ReturnStmt
//          ImplicitCastExpr -> int
//            ArrayAccess `s`
//              Number 1
int main() {
    char *s = "ab";
    int n = s[0];
    char c = n;
    while (s[n] != c) {}
    return s[1];
}
