//CompoundStmt
//  FunctionDecl
//    FunctionDeclRetType int
//    FunctionDeclName `main`
//    FunctionDeclArgs
//    FunctionDeclBody
//      CompoundStmt
//        VarDecl int `i`
//          Number 1
//        VarDecl unsigned int `u`
//          ImplicitCastExpr -> unsigned int
//            Number 2
//        VarDecl long `l`
//          ImplicitCastExpr -> long
//            Number 3
//        VarDecl short `s`
//          ImplicitCastExpr -> short
//            Number 4
//        VarDecl unsigned long `ul`
//          ImplicitCastExpr -> unsigned long
//            BinaryOperator +
//              Symbol `u`
//              ImplicitCastExpr -> unsigned int
//                Symbol `i`
//        BinaryOperator =
//          Symbol `l`
//          BinaryOperator +
//            Symbol `l`
//            ImplicitCastExpr -> long
//              Symbol `u`
//        BinaryOperator =
//          Symbol `u`
//          BinaryOperator <<
//            Symbol `u`
//            ImplicitCastExpr -> unsigned int
//              Symbol `s`
//        BinaryOperator =
//          Symbol `s`
//          ImplicitCastExpr -> short
//            BinaryOperator +
//              ImplicitCastExpr -> int
//                Symbol `s`
//              Number 1
//        ReturnStmt
//          BinaryOperator &&
//            BinaryOperator <
//              ImplicitCastExpr -> unsigned int
//                Symbol `i`
//              Symbol `u`
//            BinaryOperator >
//              Symbol `l`
//              ImplicitCastExpr -> long
//                Symbol `s`
int main() {
    int i = 1;
    unsigned int u = 2;
    long l = 3;
    short s = 4;
    unsigned long ul = u + i;
    l = l + u;
    u = u << s;
    s = s + 1;
    return i < u && l > s;
}
