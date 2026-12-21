//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:27, col:1>
//    FunctionDeclRetType <line:27, col:1> int
//    FunctionDeclName <line:27, col:1> `f`
//    FunctionDeclArgs <line:27, col:1>
//    FunctionDeclBody <line:27, col:1>
//      CompoundStmt <line:27, col:9>
//        ReturnStmt <line:28, col:3>
//          BinaryOperator <line:28, col:12> +
//            Symbol <line:28, col:10> `a`
//            FunctionCall <line:28, col:14> `b`
//              FunctionCallArgs <line:28, col:14>
//                CompoundStmt <line:28, col:14>
//                  FunctionCall <line:28, col:16> `c`
//                    FunctionCallArgs <line:28, col:16>
//                      CompoundStmt <line:28, col:16>
//                        BinaryOperator <line:28, col:27> +
//                          BinaryOperator <line:28, col:20> +
//                            Number <line:28, col:18> 1
//                            FunctionCall <line:28, col:22> `d`
//                              FunctionCallArgs <line:28, col:22>
//                                CompoundStmt <line:28, col:22>
//                                  Symbol <line:28, col:24> `e`
//                          Number <line:28, col:29> 1
//                  ImplicitCastExpr <line:28, col:33> -> void *
//                    Symbol <line:28, col:33> `f`
int f() {
  return a + b(c(1 + d(e) + 1), f);
}
