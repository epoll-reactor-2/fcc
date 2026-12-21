//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:35, col:1>
//    FunctionDeclRetType <line:35, col:1> void
//    FunctionDeclName <line:35, col:1> `f`
//    FunctionDeclArgs <line:35, col:1>
//    FunctionDeclBody <line:35, col:1>
//      CompoundStmt <line:35, col:10>
//        BinaryOperator <line:36, col:14> =
//          BinaryOperator <line:36, col:5> <<
//            Symbol <line:36, col:3> `a`
//            BinaryOperator <line:36, col:10> +
//              Symbol <line:36, col:8> `b`
//              Symbol <line:36, col:12> `c`
//          BinaryOperator <line:36, col:27> =
//            BinaryOperator <line:36, col:18> <<
//              Symbol <line:36, col:16> `a`
//              BinaryOperator <line:36, col:23> +
//                Symbol <line:36, col:21> `b`
//                Symbol <line:36, col:25> `c`
//            BinaryOperator <line:36, col:51> ==
//              BinaryOperator <line:36, col:36> ==
//                BinaryOperator <line:36, col:31> <=
//                  Symbol <line:36, col:29> `x`
//                  Symbol <line:36, col:34> `e`
//                BinaryOperator <line:36, col:46> <=
//                  BinaryOperator <line:36, col:41> >=
//                    ImplicitCastExpr <line:36, col:39> -> void *
//                      Symbol <line:36, col:39> `f`
//                    Symbol <line:36, col:44> `g`
//                  Symbol <line:36, col:49> `e`
//              BinaryOperator <line:36, col:56> >=
//                ImplicitCastExpr <line:36, col:54> -> void *
//                  Symbol <line:36, col:54> `f`
//                Symbol <line:36, col:59> `g`
void f() {
  a << b + c = a << b + c = x <= e == f >= g <= e == f >= g;
}
