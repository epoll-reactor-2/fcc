//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:15, col:1>
//    FunctionDeclRetType <line:15, col:1> void
//    FunctionDeclName <line:15, col:1> `f`
//    FunctionDeclArgs <line:15, col:1>
//    FunctionDeclBody <line:15, col:1>
//      CompoundStmt <line:15, col:10>
//        VarDecl <line:16, col:3> float `value`
//          ImplicitCastExpr <line:16, col:9> -> float
//            FloatLiteral <line:16, col:17> 3.141500
//        VarDecl <line:17, col:3> boolean `good_boolean`
//          BooleanLiteral <line:17, col:23> true
//        VarDecl <line:18, col:3> boolean `malevolent_boolean`
//          BooleanLiteral <line:18, col:29> false
void f() {
  float value = 3.1415;
  bool good_boolean = true;
  bool malevolent_boolean = false;
}
