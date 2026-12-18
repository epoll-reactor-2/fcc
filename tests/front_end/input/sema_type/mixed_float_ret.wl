//CompoundStmt
//  FunctionDecl
//    FunctionDeclRetType float
//    FunctionDeclName `f`
//    FunctionDeclArgs
//    FunctionDeclBody
//      CompoundStmt
//        ReturnStmt
//          BinaryOperator +
//            BinaryOperator +
//              ImplicitCastExpr -> float
//                BinaryOperator +
//                  ImplicitCastExpr -> float
//                    BinaryOperator +
//                      Number 1
//                      FloatLiteral 1.200000
//                  Number 3
//              FloatLiteral 4.500000
//            FloatLiteral 6.700000
float f() {
    return 1 + 1.2 + 3 + 4.5 + 6.7;
}
