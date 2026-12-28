//CompoundStmt
//  FunctionDecl
//    FunctionDeclRetType int
//    FunctionDeclName `main`
//    FunctionDeclArgs
//    FunctionDeclBody
//      CompoundStmt
//        ReturnStmt
//          ImplicitCastExpr -> int
//            BinaryOperator +
//              BinaryOperator +
//                BinaryOperator +
//                  BinaryOperator +
//                    FloatLiteral 1.000000
//                    FloatLiteral 1.200000
//                  FloatLiteral 3.000000
//                FloatLiteral 4.500000
//              FloatLiteral 6.700000
int main() {
    return 1 + 1.2 + 3 + 4.5 + 6.7;
}