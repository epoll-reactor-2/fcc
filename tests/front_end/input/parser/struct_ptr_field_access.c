//CompoundStmt <line:0, col:0>
//  StructDecl <line:54, col:1> `x`
//    CompoundStmt <line:54, col:1>
//      StructDecl <line:55, col:5> `y`
//        CompoundStmt <line:55, col:5>
//          StructDecl <line:56, col:9> `z`
//            CompoundStmt <line:56, col:9>
//              VarDecl <line:57, col:13> int * `value`
//          ArrayDecl <line:56, col:9> char [8] `z`
//          VarDecl <line:59, col:9> struct z * `z_ptr`
//      ArrayDecl <line:55, col:5> char [16] `y`
//  FunctionDecl <line:63, col:1>
//    FunctionDeclRetType <line:63, col:1> int
//    FunctionDeclName <line:63, col:1> `main`
//    FunctionDeclArgs <line:63, col:1>
//    FunctionDeclBody <line:63, col:1>
//      CompoundStmt <line:63, col:12>
//        ArrayDecl <line:64, col:5> char [16] `structure`
//        VarDecl <line:65, col:5> struct x * `ptr`
//        BinaryOperator <line:66, col:26> =
//          Prefix UnaryOperator <line:66, col:5> *
//            Prefix UnaryOperator <line:66, col:20> *
//              ImplicitCastExpr <line:66, col:15> -> int **
//                Symbol <line:66, col:6> `structure`
//          Number <line:66, col:28> 0
//        BinaryOperator <line:67, col:23> =
//          Prefix UnaryOperator <line:67, col:5> *
//            Prefix UnaryOperator <line:67, col:17> *
//              ImplicitCastExpr <line:67, col:12> -> int **
//                Symbol <line:67, col:8> `ptr`
//          Number <line:67, col:25> 1
//        BinaryOperator <line:68, col:30> =
//          Prefix UnaryOperator <line:68, col:5> *
//            Prefix UnaryOperator <line:68, col:24> *
//              ImplicitCastExpr <line:68, col:23> -> int **
//                Prefix UnaryOperator <line:68, col:17> *
//                  ImplicitCastExpr <line:68, col:17> -> struct z **
//                    BinaryOperator <line:68, col:17> +
//                      ImplicitCastExpr <line:68, col:14> -> char *
//                        Symbol <line:68, col:10> `ptr`
//                      Number <line:68, col:17> 8
//          Number <line:68, col:32> 1
//        BinaryOperator <line:69, col:26> =
//          Prefix UnaryOperator <line:69, col:5> *
//            Prefix UnaryOperator <line:69, col:20> *
//              ImplicitCastExpr <line:69, col:18> -> int **
//                Prefix UnaryOperator <line:69, col:13> *
//                  ImplicitCastExpr <line:69, col:13> -> struct z **
//                    BinaryOperator <line:69, col:13> +
//                      ImplicitCastExpr <line:69, col:9> -> char *
//                        Symbol <line:69, col:6> `ptr`
//                      Number <line:69, col:13> 8
//          Number <line:69, col:28> 2
struct x {
    struct y {
        struct z {
            int *value;
        } z;
        struct z *z_ptr;
    } y;
};

int main() {
    struct x structure;
    struct x *ptr;
    *structure.y.z.value = 0;
    *(*ptr).y.z.value = 1;
    *(*(*ptr).y.z_ptr).value = 1;
    *ptr->y.z_ptr->value = 2;
}
