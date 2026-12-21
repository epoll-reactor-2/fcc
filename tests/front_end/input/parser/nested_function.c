//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:21, col:1>
//    FunctionDeclRetType <line:21, col:1> int
//    FunctionDeclName <line:21, col:1> `return_0`
//    FunctionDeclArgs <line:21, col:1>
//    FunctionDeclBody <line:21, col:1>
//      CompoundStmt <line:21, col:16>
//        ReturnStmt <line:22, col:5>
//          Number <line:22, col:12> 0
//    FunctionDecl <line:25, col:1>
//      FunctionDeclRetType <line:25, col:1> int
//      FunctionDeclName <line:25, col:1> `main`
//      FunctionDeclArgs <line:25, col:1>
//      FunctionDeclBody <line:25, col:1>
//        CompoundStmt <line:25, col:12>
//          ReturnStmt <line:26, col:5>
//            FunctionCall <line:26, col:12> `return_0`
//              FunctionCallArgs <line:26, col:12>
/* C has no nested functions, so function is
   defined before the one, that calls it. */
int return_0() {
    return 0;
}

int main() {
    return return_0();
}
