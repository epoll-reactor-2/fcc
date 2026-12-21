//CompoundStmt <line:0, col:0>
//  StructDecl <line:65, col:1> `x`
//    CompoundStmt <line:65, col:1>
//      StructDecl <line:66, col:5> `y`
//        CompoundStmt <line:66, col:5>
//          StructDecl <line:67, col:9> `z`
//            CompoundStmt <line:67, col:9>
//              VarDecl <line:68, col:13> int * `value`
//          VarDecl <line:67, col:9> struct z `z`
//          VarDecl <line:70, col:9> struct z * `z_ptr`
//      VarDecl <line:66, col:5> struct y `y`
//  FunctionDecl <line:74, col:1>
//    FunctionDeclRetType <line:74, col:1> int
//    FunctionDeclName <line:74, col:1> `main`
//    FunctionDeclArgs <line:74, col:1>
//    FunctionDeclBody <line:74, col:1>
//      CompoundStmt <line:74, col:12>
//        VarDecl <line:75, col:5> struct x `structure`
//        VarDecl <line:76, col:5> struct x * `ptr`
//        BinaryOperator <line:77, col:26> =
//          Prefix UnaryOperator <line:77, col:5> *
//            StructMember <line:77, col:6>
//              Symbol <line:77, col:6> `structure`
//              StructMember <line:77, col:16>
//                Symbol <line:77, col:16> `y`
//                StructMember <line:77, col:18>
//                  Symbol <line:77, col:18> `z`
//                  Symbol <line:77, col:20> `value`
//          Number <line:77, col:28> 0
//        BinaryOperator <line:78, col:23> =
//          Prefix UnaryOperator <line:78, col:5> *
//            StructMember <line:78, col:7>
//              Prefix UnaryOperator <line:78, col:7> *
//                Symbol <line:78, col:8> `ptr`
//              StructMember <line:78, col:13>
//                Symbol <line:78, col:13> `y`
//                StructMember <line:78, col:15>
//                  Symbol <line:78, col:15> `z`
//                  Symbol <line:78, col:17> `value`
//          Number <line:78, col:25> 1
//        BinaryOperator <line:79, col:30> =
//          Prefix UnaryOperator <line:79, col:5> *
//            StructMember <line:79, col:7>
//              Prefix UnaryOperator <line:79, col:7> *
//                StructMember <line:79, col:9>
//                  Prefix UnaryOperator <line:79, col:9> *
//                    Symbol <line:79, col:10> `ptr`
//                  StructMember <line:79, col:15>
//                    Symbol <line:79, col:15> `y`
//                    Symbol <line:79, col:17> `z_ptr`
//              Symbol <line:79, col:24> `value`
//          Number <line:79, col:32> 1
//        BinaryOperator <line:80, col:26> =
//          Prefix UnaryOperator <line:80, col:5> *
//            StructMember <line:80, col:6>
//              Prefix UnaryOperator <line:80, col:18> *
//                StructMember <line:80, col:6>
//                  Prefix UnaryOperator <line:80, col:9> *
//                    Symbol <line:80, col:6> `ptr`
//                  StructMember <line:80, col:11>
//                    Symbol <line:80, col:11> `y`
//                    Symbol <line:80, col:13> `z_ptr`
//              Symbol <line:80, col:20> `value`
//          Number <line:80, col:28> 2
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
