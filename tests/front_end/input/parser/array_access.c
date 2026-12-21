//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:57, col:1>
//    FunctionDeclRetType <line:57, col:1> int
//    FunctionDeclName <line:57, col:1> `main`
//    FunctionDeclArgs <line:57, col:1>
//    FunctionDeclBody <line:57, col:1>
//      CompoundStmt <line:57, col:12>
//        ArrayDecl <line:58, col:5> int [2] `array`
//        ArrayDecl <line:59, col:5> int [2][3][20] `matrix`
//        BinaryOperator <line:60, col:16> =
//          ArrayAccess <line:60, col:5> `array`
//            Number <line:60, col:13> 0
//          Number <line:60, col:18> 0
//        BinaryOperator <line:61, col:16> =
//          ArrayAccess <line:61, col:5> `array`
//            Symbol <line:61, col:11> `var`
//          Number <line:61, col:18> 1
//        BinaryOperator <line:62, col:19> =
//          ArrayAccess <line:62, col:5> `array`
//            Prefix UnaryOperator <line:62, col:11> *
//              Prefix UnaryOperator <line:62, col:12> *
//                Prefix UnaryOperator <line:62, col:13> *
//                  Symbol <line:62, col:14> `var`
//          Prefix UnaryOperator <line:62, col:21> *
//            Prefix UnaryOperator <line:62, col:22> *
//              Symbol <line:62, col:23> `var`
//        FunctionCall <line:63, col:5> `function_call`
//          FunctionCallArgs <line:63, col:5>
//            CompoundStmt <line:63, col:5>
//              ArrayAccess <line:63, col:19> `array`
//                Number <line:63, col:25> 0
//              ArrayAccess <line:63, col:29> `array`
//                Number <line:63, col:35> 1
//        ReturnStmt <line:64, col:5>
//          Prefix UnaryOperator <line:64, col:18> *
//            ImplicitCastExpr <line:64, col:18> -> int *
//              BinaryOperator <line:64, col:18> +
//                ImplicitCastExpr <line:64, col:18> -> char *
//                  Symbol <line:64, col:12> `matrix`
//                BinaryOperator <line:64, col:18> +
//                  BinaryOperator <line:64, col:18> +
//                    BinaryOperator <line:64, col:18> *
//                      Number <line:64, col:19> 0
//                      Number <line:64, col:18> 240
//                    BinaryOperator <line:64, col:18> *
//                      Number <line:64, col:22> 1
//                      Number <line:64, col:18> 80
//                  BinaryOperator <line:64, col:18> *
//                    BinaryOperator <line:64, col:35> +
//                      BinaryOperator <line:64, col:27> +
//                        Number <line:64, col:25> 2
//                        BinaryOperator <line:64, col:31> *
//                          Number <line:64, col:29> 3
//                          Number <line:64, col:33> 4
//                      Number <line:64, col:37> 5
//                    Number <line:64, col:18> 4
int main() {
    int array[2];
    int matrix[2][3][20];
    array[  0] = 0;
    array[var] = 1;
    array[***var] = **var;
    function_call(array[0], array[1]);
    return matrix[0][1][2 + 3 * 4 + 5];
}
