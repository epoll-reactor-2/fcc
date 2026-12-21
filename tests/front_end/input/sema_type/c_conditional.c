//CompoundStmt
//  FunctionDecl
//    FunctionDeclRetType int
//    FunctionDeclName `main`
//    FunctionDeclArgs
//    FunctionDeclBody
//      CompoundStmt
//        VarDecl char `c`
//          CharLiteral 'a'
//        VarDecl int `i`
//          Number 1
//        VarDecl int `r`
//          ConditionalOperator
//            Symbol `i`
//            ImplicitCastExpr -> int
//              Symbol `c`
//            Symbol `i`
//        BinaryOperator =
//          Symbol `r`
//          BinaryOperator +
//            Prefix UnaryOperator -
//              ImplicitCastExpr -> int
//                Symbol `c`
//            Prefix UnaryOperator ~
//              ImplicitCastExpr -> int
//                Symbol `c`
//        SwitchStmt
//          SwitchStmtCondition
//            ImplicitCastExpr -> int
//              Symbol `c`
//          SwitchStmtBody
//            CompoundStmt
//              CaseStmt
//                Number 97
//                CompoundStmt
//                  BinaryOperator =
//                    Symbol `r`
//                    Prefix UnaryOperator !
//                      Symbol `c`
//        ReturnStmt
//          Symbol `r`
int main() {
    char c = 'a';
    int i = 1;
    int r = i ? c : i;
    r = -c + ~c;
    switch (c) {
    case 'a':
        r = !c;
    }
    return r;
}
