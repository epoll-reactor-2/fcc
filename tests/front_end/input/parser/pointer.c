//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:28, col:1>
//    FunctionDeclRetType <line:28, col:1> void
//    FunctionDeclName <line:28, col:1> `f`
//    FunctionDeclArgs <line:28, col:1>
//      CompoundStmt <line:28, col:71>
//        VarDecl <line:28, col:8> int * `ptr`
//        VarDecl <line:28, col:18> int ** `double_ptr`
//        VarDecl <line:28, col:36> struct struct_type **** `triple_ptr`
//    FunctionDeclBody <line:28, col:1>
//      CompoundStmt <line:28, col:73>
//        VarDecl <line:29, col:5> int * `a`
//          Symbol <line:29, col:14> `ptr`
//        VarDecl <line:30, col:5> int ** `aa`
//          Symbol <line:30, col:16> `double_ptr`
//        VarDecl <line:31, col:5> int *** `aaa`
//          Prefix UnaryOperator <line:31, col:18> &
//            Symbol <line:31, col:19> `aa`
//        ArrayDecl <line:32, col:5> int **** [10] `aaaa`
//        Prefix UnaryOperator <line:33, col:5> *
//          Symbol <line:33, col:6> `a`
//        Prefix UnaryOperator <line:34, col:5> *
//          Prefix UnaryOperator <line:34, col:6> *
//            Prefix UnaryOperator <line:34, col:7> *
//              Symbol <line:34, col:8> `aaa`
//        Prefix UnaryOperator <line:35, col:5> &
//          Symbol <line:35, col:6> `a`
void f(int *ptr, int **double_ptr, struct struct_type ***triple_ptr[2]) {
    int *a = ptr;
    int **aa = double_ptr;
    int ***aaa = &aa;
    int ****aaaa[10];
    *a;
    ***aaa;
    &a;
}
