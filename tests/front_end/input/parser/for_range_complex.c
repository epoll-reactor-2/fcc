//CompoundStmt <line:0, col:0>
//  StructDecl <line:57, col:9> `structure_type`
//    CompoundStmt <line:57, col:9>
//      VarDecl <line:57, col:33> int `value`
//  StructDecl <line:58, col:9> `another_type`
//    CompoundStmt <line:58, col:9>
//      VarDecl <line:58, col:31> int `value`
//  FunctionDecl <line:60, col:1>
//    FunctionDeclRetType <line:60, col:1> void
//    FunctionDeclName <line:60, col:1> `f`
//    FunctionDeclArgs <line:60, col:1>
//    FunctionDeclBody <line:60, col:1>
//      CompoundStmt <line:60, col:10>
//        ForRangeStmt <line:61, col:3>
//          ForRangeIterStmt <line:61, col:8>
//            ArrayDecl <line:61, col:8> char [4] `i`
//          ForRangeTargetStmt <line:61, col:27>
//            FunctionCall <line:61, col:27> `f`
//              FunctionCallArgs <line:61, col:27>
//                CompoundStmt <line:61, col:27>
//                  FunctionCall <line:61, col:29> `g`
//                    FunctionCallArgs <line:61, col:29>
//                      CompoundStmt <line:61, col:29>
//                        FunctionCall <line:61, col:31> `h`
//                          FunctionCallArgs <line:61, col:31>
//          ForRangeStmtBody <line:61, col:38>
//            CompoundStmt <line:61, col:38>
//              ForRangeStmt <line:62, col:5>
//                ForRangeIterStmt <line:62, col:10>
//                  VarDecl <line:62, col:10> struct another_type * `j`
//                ForRangeTargetStmt <line:62, col:44>
//                  BinaryOperator <line:62, col:44> <<
//                    BinaryOperator <line:62, col:33> +
//                      Symbol <line:62, col:28> `this`
//                      BinaryOperator <line:62, col:38> *
//                        Symbol <line:62, col:35> `is`
//                        Symbol <line:62, col:40> `any`
//                    Symbol <line:62, col:47> `operator`
//                ForRangeStmtBody <line:62, col:57>
//                  CompoundStmt <line:62, col:57>
//                    ForRangeStmt <line:63, col:7>
//                      ForRangeIterStmt <line:63, col:12>
//                        VarDecl <line:63, col:12> int *** `ptr`
//                      ForRangeTargetStmt <line:63, col:25>
//                        FunctionCall <line:63, col:25> `y`
//                          FunctionCallArgs <line:63, col:25>
//                      ForRangeStmtBody <line:63, col:30>
//                        CompoundStmt <line:63, col:30>
//                          ForRangeStmt <line:64, col:9>
//                            ForRangeIterStmt <line:64, col:14>
//                              ArrayDecl <line:64, col:14> int [2] `arr`
//                            ForRangeTargetStmt <line:64, col:27>
//                              FunctionCall <line:64, col:27> `x`
//                                FunctionCallArgs <line:64, col:27>
//                            ForRangeStmtBody <line:64, col:32>
//                              CompoundStmt <line:64, col:32>
typedef struct structure_type { int value; } structure_type;
typedef struct another_type { int value; } another_type;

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
