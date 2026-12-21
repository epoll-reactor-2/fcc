//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:36, col:1>
//    FunctionDeclRetType <line:36, col:1> int
//    FunctionDeclName <line:36, col:1> `f`
//    FunctionDeclArgs <line:36, col:1>
//    FunctionDeclBody <line:36, col:1>
//      CompoundStmt <line:36, col:9>
//        ReturnStmt <line:37, col:5>
//          Number <line:37, col:12> 1
//    FunctionDecl <line:40, col:1>
//      FunctionDeclRetType <line:40, col:1> int
//      FunctionDeclName <line:40, col:1> `main`
//      FunctionDeclArgs <line:40, col:1>
//      FunctionDeclBody <line:40, col:1>
//        CompoundStmt <line:40, col:12>
//          VarDecl <line:41, col:5> int `a`
//            Number <line:41, col:13> 2
//          VarDecl <line:43, col:5> struct x * `y`
//          VarDecl <line:44, col:5> struct x ** `z`
//          BinaryOperator <line:46, col:7> *
//            Symbol <line:46, col:5> `a`
//            FunctionCall <line:46, col:8> `f`
//              FunctionCallArgs <line:46, col:8>
//          VarDecl <line:47, col:5> int `first`
//            BinaryOperator <line:47, col:21> *
//              FunctionCall <line:47, col:17> `f`
//                FunctionCallArgs <line:47, col:17>
//              Symbol <line:47, col:23> `a`
//          VarDecl <line:48, col:5> int `second`
//            BinaryOperator <line:48, col:20> *
//              Symbol <line:48, col:18> `a`
//              FunctionCall <line:48, col:22> `f`
//                FunctionCallArgs <line:48, col:22>
typedef struct x x;

int f() {
    return 1;
}

int main() {
    int a = 2;
    /* Declarations, `x` is a type. */
    x *y;
    x **z;
    /* Multiplication, `a` is a variable. */
    a *f();
    int first = f() * a;
    int second = a * f();
}
