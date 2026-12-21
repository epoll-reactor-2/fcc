//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:54, col:1>
//    FunctionDeclRetType <line:54, col:1> void
//    FunctionDeclName <line:54, col:1> `f`
//    FunctionDeclArgs <line:54, col:1>
//    FunctionDeclBody <line:54, col:1>
//      CompoundStmt <line:54, col:10>
//        ForRangeStmt <line:55, col:3>
//          ForRangeIterStmt <line:55, col:8>
//            VarDecl <line:55, col:8> struct structure_type `i`
//          ForRangeTargetStmt <line:55, col:27>
//            FunctionCall <line:55, col:27> `f`
//              FunctionCallArgs <line:55, col:27>
//                CompoundStmt <line:55, col:27>
//                  FunctionCall <line:55, col:29> `g`
//                    FunctionCallArgs <line:55, col:29>
//                      CompoundStmt <line:55, col:29>
//                        FunctionCall <line:55, col:31> `h`
//                          FunctionCallArgs <line:55, col:31>
//          ForRangeStmtBody <line:55, col:38>
//            CompoundStmt <line:55, col:38>
//              ForRangeStmt <line:56, col:5>
//                ForRangeIterStmt <line:56, col:10>
//                  VarDecl <line:56, col:10> struct another_type * `j`
//                ForRangeTargetStmt <line:56, col:44>
//                  BinaryOperator <line:56, col:44> <<
//                    BinaryOperator <line:56, col:33> +
//                      Symbol <line:56, col:28> `this`
//                      BinaryOperator <line:56, col:38> *
//                        Symbol <line:56, col:35> `is`
//                        Symbol <line:56, col:40> `any`
//                    Symbol <line:56, col:47> `operator`
//                ForRangeStmtBody <line:56, col:57>
//                  CompoundStmt <line:56, col:57>
//                    ForRangeStmt <line:57, col:7>
//                      ForRangeIterStmt <line:57, col:12>
//                        VarDecl <line:57, col:12> int *** `ptr`
//                      ForRangeTargetStmt <line:57, col:25>
//                        FunctionCall <line:57, col:25> `y`
//                          FunctionCallArgs <line:57, col:25>
//                      ForRangeStmtBody <line:57, col:30>
//                        CompoundStmt <line:57, col:30>
//                          ForRangeStmt <line:58, col:9>
//                            ForRangeIterStmt <line:58, col:14>
//                              ArrayDecl <line:58, col:14> int [2] `arr`
//                            ForRangeTargetStmt <line:58, col:27>
//                              FunctionCall <line:58, col:27> `x`
//                                FunctionCallArgs <line:58, col:27>
//                            ForRangeStmtBody <line:58, col:32>
//                              CompoundStmt <line:58, col:32>
typedef struct structure_type structure_type;
typedef struct another_type another_type;

void f() {
  for (structure_type i : f(g(h()))) {
    for (another_type *j : this + is * any << operator) {
      for (int ***ptr : y()) {
        for (int arr[2] : x()) {
          /* Code. */
        }
      }
    }
  }
}
